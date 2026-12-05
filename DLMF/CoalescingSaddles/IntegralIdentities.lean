/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Definitions
public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
import DLMF.Airy.SquareTools
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContoursAndSymmetries
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContourRotation
import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries

/-!
# Integral identities for the canonical integrals

The squared moduli of the canonical integrals as integrals of canonical integrals of lower
"dimension" (DLMF §36.9, 36.9.1–36.9.9). Notation: `Ψ₁(x) = cuspoidIntegral 1 ![x]`,
`Ψ₂(x, y) = cuspoidIntegral 2 ![x, y]`, `Ψ₃(x, y, z) = cuspoidIntegral 3 ![x, y, z]`.

## Main results

* `normSq_cuspoidIntegral_one_eq_integral`, `airyAi_sq_eq_integral`: `|Ψ₁(x)|²` and `Ai(x)²`
  as integrals of `Ψ₁` and `Ai` (DLMF 36.9.1, 36.9.2).
* `normSq_cuspoidIntegral_one_eq_improper`: `|Ψ₁(x)|²` as an improper cosine integral
  (DLMF 36.9.3).
* `normSq_cuspoidIntegral_two_eq_integral`, `normSq_cuspoidIntegral_two_eq_integral_cos`:
  `|Ψ₂(x, y)|²` as integrals of `Ψ₁` (DLMF 36.9.4, 36.9.5).
* `normSq_cuspoidIntegral_three_eq_integral`, `normSq_cuspoidIntegral_three_eq_integral_re`:
  `|Ψ₃(x, y, z)|²` as integrals of `Ψ₃` and `Ψ₂` (DLMF 36.9.6, 36.9.7).
* `normSq_hyperbolicUmbilicIntegral_eq_integral`: `|Ψ^{(H)}|²` as a double integral of Airy
  functions (DLMF 36.9.8).
* `normSq_ellipticUmbilicIntegral_eq_integral`: `|Ψ^{(E)}|²` as an iterated integral of
  `Ai · Bi` (DLMF 36.9.9).

## Implementation notes

Where the integral of DLMF converges absolutely (36.9.1, 36.9.2, 36.9.4–36.9.8) the statement
includes the integrability of the integrand; 36.9.3 converges only conditionally (the integrand is
of size `u^{-1/2}`) and is stated as the limit of `∫_0^R` as `R → ∞`; 36.9.9 is stated as the
iterated integral of DLMF, with the inner `θ`-integral over `[0, 2π]` and the outer `u`-integral
as a limit of `∫_0^R` (the integrand `Ai(w)Bi(w̄)` grows like `exp(c u³)` in some directions, so
the double integral is not absolutely convergent).

The proof of 36.9.3 starts from 36.9.1: on the right ray of the contour of `Ψ₁`, Fubini and the
complex Gaussian integral turn `∫_0^∞ Ψ₁(2^{2/3}(3u² + x)) du` into an `r^{-1/2}`-weighted ray
integral, and `r = ρ²` makes it the right tail of `Ψ₄(0, 2^{2/3}x, 0, 0)`, whose real-axis improper
integral is 36.2.4; the partial integrals of 36.9.3 become those tails under `u = v²`.

Numerical checks (mpmath, rotated-contour quadrature for the canonical integrals): 36.9.1–36.9.8
agree to 6–15 digits at sample points. For 36.9.9 the inner `θ`-integral involves cancellation
from `10^{50}` and the partial `u`-integrals oscillate; the check was inconclusive.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace DLMF.CoalescingSaddles

/-- `|Ψ₁(x)|² = 2^{5/3} ∫_0^∞ Ψ₁(2^{2/3}(3u² + x)) du` (DLMF 36.9.1). -/
@[dlmf 36.9.E1]
theorem normSq_cuspoidIntegral_one_eq_integral (x : ℝ) :
    IntegrableOn (fun u : ℝ => cuspoidIntegral 1 ![(2 : ℝ) ^ (2 / 3 : ℝ) * (3 * u ^ 2 + x)])
        (Ioi 0) ∧
      ((‖cuspoidIntegral 1 ![x]‖ ^ 2 : ℝ) : ℂ) = (((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) : ℂ) *
        ∫ u in Ioi (0 : ℝ), cuspoidIntegral 1 ![(2 : ℝ) ^ (2 / 3 : ℝ) * (3 * u ^ 2 + x)] := by
  set a : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ) with ha_def
  have ha : 0 < a := by positivity
  have ha3 : a ^ 3 = 3 := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  set c : ℝ := DLMF.Airy.AiSquare.scale
  have hc : c = (2 : ℝ) ^ (2 / 3 : ℝ) := rfl
  have hc53 : (2 : ℝ) ^ (5 / 3 : ℝ) = 2 * c := by
    rw [hc, show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one]
  set g : ℝ → ℝ := fun t => DLMF.Airy.Real.airyAi (c * (x / a + t ^ 2))
  have hgi : Integrable g :=
    DLMF.Airy.AiSquare.integrable DLMF.Airy.AiSquare.decay_ai DLMF.Airy.AiSquare.continuous_ai
      DLMF.Airy.AiSquare.scale_pos (x / a)
  have hrep := DLMF.Airy.AiSquare.scale_mul_tailIntegral (x / a)
  have hF : DLMF.Airy.AiSquare.tailIntegral (x / a) = ∫ t in Ioi 0, g t := rfl
  have hfun : (fun u : ℝ => cuspoidIntegral 1 ![(2 : ℝ) ^ (2 / 3 : ℝ) * (3 * u ^ 2 + x)]) =
      fun u : ℝ => (((2 * π / a) * g (a * u) : ℝ) : ℂ) := by
    funext u
    rw [cuspoidIntegral_one, DLMF.Airy.airyAi_ofReal_eq, ← ha_def, ← hc]
    have : c * (3 * u ^ 2 + x) / a = c * (x / a + (a * u) ^ 2) := by
      field_simp
      rw [← ha3]; ring
    rw [this]; push_cast; ring
  have hint : Integrable (fun u : ℝ => (((2 * π / a) * g (a * u) : ℝ) : ℂ)) :=
    ((hgi.comp_mul_left' ha.ne').const_mul _).ofReal
  refine ⟨hfun ▸ hint.integrableOn, ?_⟩
  rw [hfun, integral_complex_ofReal, integral_const_mul,
    integral_comp_mul_left_Ioi g 0 ha, mul_zero, ← hF, cuspoidIntegral_one,
    DLMF.Airy.airyAi_ofReal_eq, hc53, ← ha_def]
  rw [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have : ‖(2 * π / (a : ℂ))‖ = 2 * π / a := by
    rw [show (2 * π / (a : ℂ)) = ((2 * π / a : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [this, smul_eq_mul]
  have hc0 : 0 < c := DLMF.Airy.AiSquare.scale_pos
  have hF' : DLMF.Airy.AiSquare.tailIntegral (x / a) = π *
      DLMF.Airy.Real.airyAi (x / a) ^ 2 / c := by
    field_simp; linarith
  rw [hF']
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc0.ne'
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  push_cast
  field_simp

/-- `Ai(x)² = (2^{2/3}/π) ∫_0^∞ Ai(2^{2/3}(u² + x)) du` for real `x` (DLMF 36.9.2). -/
@[dlmf 36.9.E2]
theorem airyAi_sq_eq_integral (x : ℝ) :
    IntegrableOn (fun u : ℝ => Airy.airyAi (((2 : ℝ) ^ (2 / 3 : ℝ) * (u ^ 2 + x) : ℝ) : ℂ))
        (Ioi 0) ∧
      Airy.airyAi (x : ℂ) ^ 2 = (((2 : ℝ) ^ (2 / 3 : ℝ) / π : ℝ) : ℂ) *
        ∫ u in Ioi (0 : ℝ), Airy.airyAi (((2 : ℝ) ^ (2 / 3 : ℝ) * (u ^ 2 + x) : ℝ) : ℂ) := by
  simp_rw [add_comm _ x]
  exact DLMF.Airy.airyAi_sq_eq_integral x

/-! ### The improper cosine integral for `|Ψ₁|²` (36.9.3) -/

/-- The right ray integrand of `Ψ₁(w)`: `e^{iπ/6} exp(i((re^{iπ/6})³ + w re^{iπ/6}))`. -/
private noncomputable def foldRay (w r : ℝ) : ℂ :=
  exp (((π / 6 : ℝ) : ℂ) * I) * exp (I * (((r : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I)) ^ 3 +
    (w : ℂ) * ((r : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I))))

/-- The contour angle of `Ψ₁` is `π/6`. -/
private lemma cuspoidAngle_one' : cuspoidAngle 1 = π / 6 := by
  unfold cuspoidAngle; norm_num

/-- `Ψ₁(w) = 2 Re ∫_0^∞ foldRay w r dr` for real `w`. -/
private lemma cuspoidIntegral_one_eq_two_re (w : ℝ) :
    cuspoidIntegral 1 ![w] = ((2 * (∫ r in Ioi (0 : ℝ), foldRay w r).re : ℝ) : ℂ) := by
  set f : ℝ → ℂ := fun r => cuspoidContourDir 1 r *
    exp (I * cuspoidPotential 1 (cuspoidContour 1 r) ![w]) with hf
  have hint : Integrable f := by
    have := integrable_cuspoidIntegrand 1 ![w] one_pos
    simpa only [ofReal_one, mul_one] using this
  have hpot (t : ℂ) : cuspoidPotential 1 t ![w] = t ^ 3 + (w : ℂ) * t := by
    simp [cuspoidPotential]
  have hpos : ∀ r : ℝ, 0 < r → f r = foldRay w r := fun r hr => by
    simp only [hf, foldRay, cuspoidContour, cuspoidContourDir_of_nonneg 1 hr.le, cuspoidAngle_one',
      hpot]
  have hneg : ∀ r : ℝ, 0 < r → f (-r) = (starRingEnd ℂ) (foldRay w r) := fun r hr => by
    simp only [hf, foldRay, cuspoidContour, cuspoidContourDir_of_odd_of_neg (by decide : ¬ Even 1)
      (by linarith : -r < 0), cuspoidAngle_one', hpot, map_mul, ← exp_conj]
    simp only [map_add, map_mul, map_pow, conj_ofReal, conj_I, ← exp_conj]
    rw [show ((π / 6 : ℝ) : ℂ) * -I = -((π / 6 : ℝ) : ℂ) * I by ring]
    set E := cexp (-((π / 6 : ℝ) : ℂ) * I)
    push_cast
    ring_nf
  have h := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [compl_Ioi] at h
  have hc : ∫ r in Iic (0 : ℝ), f r = (starRingEnd ℂ) (∫ r in Ioi (0 : ℝ), foldRay w r) := by
    rw [← integral_conj, show Iic (0 : ℝ) = Iic (-0) by simp, ← integral_comp_neg_Ioi (0 : ℝ) f]
    exact setIntegral_congr_fun measurableSet_Ioi fun r (hr : r ∈ Ioi 0) => hneg r hr
  have hp : ∫ r in Ioi (0 : ℝ), f r = ∫ r in Ioi (0 : ℝ), foldRay w r :=
    setIntegral_congr_fun measurableSet_Ioi fun r (hr : r ∈ Ioi 0) => hpos r hr
  have : cuspoidIntegral 1 ![w] = ∫ r, f r := rfl
  rw [this, ← h, hc, hp, add_conj]

/-- `(e^{iπ/6})³ = i`. -/
private lemma exp_pi_div_six_pow_three : exp (((π / 6 : ℝ) : ℂ) * I) ^ 3 = I := by
  rw [← exp_nat_mul, show ((3 : ℕ) : ℂ) * (((π / 6 : ℝ) : ℂ) * I) = ((π / 2 : ℝ) : ℂ) * I by
    push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- `Im e^{iπ/6} = 1/2`. -/
private lemma exp_pi_div_six_im : (exp (((π / 6 : ℝ) : ℂ) * I)).im = 1 / 2 := by
  rw [exp_ofReal_mul_I_im, Real.sin_pi_div_six]

/-- `‖foldRay w r‖ = exp(-r³ - wr/2)`. -/
private lemma norm_foldRay (w r : ℝ) : ‖foldRay w r‖ = Real.exp (-(r ^ 3) - w * r / 2) := by
  unfold foldRay
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_exp, mul_pow, exp_pi_div_six_pow_three]
  congr 1
  simp only [mul_add, add_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    exp_pi_div_six_im]
  simp [pow_succ]
  ring

/-- Splitting a sum of arguments: `foldRay (w₁ + w₂) r = foldRay w₁ r · exp(i w₂ r e^{iπ/6})`. -/
private lemma foldRay_add (w₁ w₂ r : ℝ) : foldRay (w₁ + w₂) r =
    foldRay w₁ r * exp (I * (w₂ : ℂ) * ((r : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I))) := by
  unfold foldRay
  rw [mul_assoc]
  congr 1
  rw [← exp_add]
  congr 1
  push_cast; ring

/-- The integrand of the double integral behind 36.9.3 is continuous. -/
private lemma continuous_foldRay_prod (c x : ℝ) :
    Continuous (fun p : ℝ × ℝ => foldRay (c * (3 * p.2 ^ 2 + x)) p.1) := by
  unfold foldRay; fun_prop

/-- The integrand of the double integral behind 36.9.3 is integrable on the quarter plane. -/
private lemma integrable_foldRay_prod (c x : ℝ) (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ => foldRay (c * (3 * p.2 ^ 2 + x)) p.1)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hcont := continuous_foldRay_prod c x
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  have hnorm : ∀ r u : ℝ, ‖foldRay (c * (3 * u ^ 2 + x)) r‖ =
      Real.exp (-(r ^ 3) - c * x * r / 2) * Real.exp (-(3 * c * r / 2) * u ^ 2) := by
    intro r u
    rw [norm_foldRay, ← Real.exp_add]; congr 1; ring
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    refine Integrable.mono' (((integrable_exp_neg_mul_sq (b := 3 * c * r / 2)
      (by positivity)).const_mul (Real.exp (-(r ^ 3) - c * x * r / 2))).integrableOn)
      (hcont.comp (Continuous.prodMk_right r)).aestronglyMeasurable
      (ae_of_all _ fun u => (hnorm r u).le)
  · set C : ℝ := (1 + |c * x| / 2) ^ 2
    set K : ℝ := √(2 * π / (3 * c)) / 2
    have hval : ∀ r ∈ Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), ‖foldRay (c * (3 * u ^ 2 + x)) r‖ =
        Real.exp (-(r ^ 3) - c * x * r / 2) * (√(π / (3 * c * r / 2)) / 2) := by
      intro r _
      simp_rw [hnorm]
      rw [integral_const_mul, integral_gaussian_Ioi]
    have hG := (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)).const_mul (K * Real.exp C)
    refine (Integrable.mono' (f := fun r => Real.exp (-(r ^ 3) - c * x * r / 2) *
      (√(π / (3 * c * r / 2)) / 2)) hG ?_ ?_).congr ?_
    · exact (by fun_prop : Measurable fun r : ℝ => Real.exp (-(r ^ 3) - c * x * r / 2) *
        (√(π / (3 * c * r / 2)) / 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : √(π / (3 * c * r / 2)) / 2 = K * r ^ ((1 / 2 : ℝ) - 1) := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hr.le,
          ← Real.sqrt_eq_rpow, show π / (3 * c * r / 2) = 2 * π / (3 * c) / r by
            field_simp, Real.sqrt_div' _ hr.le]
        ring
      have h2 : Real.exp (-(r ^ 3) - c * x * r / 2) ≤ Real.exp C * Real.exp (-r) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hab := neg_abs_le (c * x)
        have hA : 1 ≤ 1 + |c * x| / 2 := by linarith [abs_nonneg (c * x)]
        have hr3 : (1 + |c * x| / 2) * r - C ≤ r ^ 3 := by
          rcases le_total r (1 + |c * x| / 2) with h | h
          · have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 + |c * x| / 2)
            have : (1 + |c * x| / 2) * (1 + |c * x| / 2) = C := by simp only [C]; ring
            nlinarith [pow_pos hr 3]
          · have h2 := mul_le_mul h h (by linarith) (by linarith)
            have h3 := mul_le_mul_of_nonneg_left h2 hr.le
            have hC0 : 0 ≤ C := by positivity
            nlinarith
        nlinarith
      rw [h1]
      calc Real.exp (-(r ^ 3) - c * x * r / 2) * (K * r ^ ((1 / 2 : ℝ) - 1)) ≤
          Real.exp C * Real.exp (-r) * (K * r ^ ((1 / 2 : ℝ) - 1)) := by gcongr
        _ = K * Real.exp C * (Real.exp (-r) * r ^ ((1 / 2 : ℝ) - 1)) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact (hval r hr).symm

/-- `(π/b)^{1/2} = √(π/(3cr)) e^{iπ/6}` for `b = -3icr e^{iπ/6} = 3cr e^{-iπ/3}`. -/
private lemma cpow_half_gaussian {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ((π : ℂ) / (-(I * ((3 * c : ℝ) : ℂ) * ((r : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I))))) ^
        (1 / 2 : ℂ) = (√(π / (3 * c * r)) : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I) := by
  have hI : exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; push_cast; ring
  have hE : -(I * ((3 * c : ℝ) : ℂ) * ((r : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I))) =
      ((3 * c * r : ℝ) : ℂ) * exp (((-(π / 3) : ℝ) : ℂ) * I) := by
    rw [show (((-(π / 3) : ℝ) : ℂ) * I) = ((-(π / 2) : ℝ) : ℂ) * I + ((π / 6 : ℝ) : ℂ) * I by
      push_cast; ring, exp_add, hI]
    push_cast; ring
  rw [hE, div_eq_mul_inv, mul_inv, ← exp_neg, ← mul_assoc, ← ofReal_inv, ← ofReal_mul,
    show -(((-(π / 3) : ℝ) : ℂ) * I) = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) (exp_ne_zero _)),
    log_ofReal_mul (by positivity) (exp_ne_zero _), log_exp (by
      simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re]; norm_num; linarith [Real.pi_pos])
      (by simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re]; norm_num; linarith [Real.pi_pos]),
    add_mul, exp_add, Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
  · congr 1
    · rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)), ← ofReal_log (by positivity)]
      congr 2
      field_simp
      push_cast; norm_num
    · congr 1; push_cast; ring_nf

/-- The `u`-integral of the double integral behind 36.9.3, by the complex Gaussian integral. -/
private lemma integral_foldRay_gaussian {c : ℝ} (hc : 0 < c) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi (0 : ℝ), foldRay (c * (3 * u ^ 2 + x)) r =
      foldRay (c * x) r * ((√(π / (3 * c * r)) : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I) / 2) := by
  set b : ℂ := -(I * ((3 * c : ℝ) : ℂ) * ((r : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I))) with hb
  have hbre : 0 < b.re := by
    have : b.re = 3 * c * r / 2 := by
      rw [hb]
      simp only [neg_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, exp_pi_div_six_im]
      ring
    rw [this]; positivity
  have hpt : ∀ u : ℝ, foldRay (c * (3 * u ^ 2 + x)) r =
      foldRay (c * x) r * exp (-b * (u : ℂ) ^ 2) := fun u => by
    rw [show c * (3 * u ^ 2 + x) = c * x + 3 * c * u ^ 2 by ring, foldRay_add]
    congr 2
    simp only [hb]; push_cast; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussian_complex_Ioi hbre, cpow_half_gaussian hc hr]

/-- The integrand of `Ψ₄(0, w, 0, 0)` on its contour `ρ e^{iπ/12}`. -/
private lemma cuspoidIntegrand_four (w ρ : ℝ) :
    cuspoidContourDir 4 ρ * exp (I * cuspoidPotential 4 (cuspoidContour 4 ρ) ![0, w, 0, 0]) =
      exp (((π / 12 : ℝ) : ℂ) * I) * exp (I * (((ρ : ℂ) * exp (((π / 12 : ℝ) : ℂ) * I)) ^ 6 +
        (w : ℂ) * ((ρ : ℂ) * exp (((π / 12 : ℝ) : ℂ) * I)) ^ 2)) := by
  have hθ : (cuspoidAngle 4 : ℂ) = ((π / 12 : ℝ) : ℂ) := by
    unfold cuspoidAngle; push_cast; ring
  simp only [cuspoidContour, cuspoidContourDir_of_even (by decide : Even 4), hθ, cuspoidPotential,
    Fin.sum_univ_four]
  simp

/-- `foldRay w (ρ²) = e^{iπ/12} ×` the integrand of `Ψ₄(0, w, 0, 0)`. -/
private lemma foldRay_sq (w ρ : ℝ) : foldRay w (ρ ^ 2) = exp (((π / 12 : ℝ) : ℂ) * I) *
    (cuspoidContourDir 4 ρ * exp (I * cuspoidPotential 4 (cuspoidContour 4 ρ) ![0, w, 0, 0])) := by
  rw [cuspoidIntegrand_four]
  have h : exp (((π / 6 : ℝ) : ℂ) * I) = exp (((π / 12 : ℝ) : ℂ) * I) ^ 2 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  unfold foldRay
  rw [h]
  push_cast
  ring_nf

/-- `Ψ₄(0, w, 0, 0) = 2 e^{-iπ/12} ∫_0^∞ foldRay w (ρ²) dρ` (the integrand is even). -/
private lemma cuspoidIntegral_four_eq (w : ℝ) :
    cuspoidIntegral 4 ![0, w, 0, 0] = 2 * exp (-(((π / 12 : ℝ) : ℂ) * I)) *
      ∫ ρ in Ioi (0 : ℝ), foldRay w (ρ ^ 2) := by
  set q : ℝ → ℂ := fun ρ => cuspoidContourDir 4 ρ *
    exp (I * cuspoidPotential 4 (cuspoidContour 4 ρ) ![0, w, 0, 0]) with hq
  have hint : Integrable q := by
    have := integrable_cuspoidIntegrand 4 ![0, w, 0, 0] one_pos
    simpa only [ofReal_one, mul_one] using this
  have heven : ∀ ρ, q (-ρ) = q ρ := fun ρ => by
    simp only [hq, cuspoidIntegrand_four]; push_cast; ring_nf
  have h := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [compl_Ioi] at h
  have hc : ∫ ρ in Iic (0 : ℝ), q ρ = ∫ ρ in Ioi (0 : ℝ), q ρ := by
    rw [show Iic (0 : ℝ) = Iic (-0) by simp, ← integral_comp_neg_Ioi (0 : ℝ) q]
    simp_rw [heven]
  have : cuspoidIntegral 4 ![0, w, 0, 0] = ∫ ρ, q ρ := rfl
  rw [this, ← h, hc]
  simp_rw [foldRay_sq, integral_const_mul]
  rw [← mul_assoc, mul_assoc 2, ← exp_add, neg_add_cancel, exp_zero, mul_one, two_mul]

/-- The substitution `r = ρ²`: `∫_0^∞ r^{-1/2} foldRay w r dr = 2 ∫_0^∞ foldRay w (ρ²) dρ`. -/
private lemma integral_rpow_mul_foldRay (w : ℝ) :
    ∫ r in Ioi (0 : ℝ), ((r ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * foldRay w r =
      2 * ∫ ρ in Ioi (0 : ℝ), foldRay w (ρ ^ 2) := by
  rw [← integral_comp_rpow_Ioi _ (two_ne_zero : (2 : ℝ) ≠ 0), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) => ?_
  simp only [real_smul]
  rw [← Real.rpow_mul hρ.le, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, abs_two]
  have : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  push_cast
  field_simp

/-- `|Ψ₁(x)|² = 2^{5/3} √(π/(3c)) Re(e^{iπ/4} Ψ₄(0, cx, 0, 0))` with `c = 2^{2/3}`: 36.9.1, Fubini,
the complex Gaussian integral and the substitution `r = ρ²`. -/
private lemma normSq_cuspoidIntegral_one_eq_re (x : ℝ) :
    ‖cuspoidIntegral 1 ![x]‖ ^ 2 = (2 : ℝ) ^ (5 / 3 : ℝ) *
      √(π / (3 * (2 : ℝ) ^ (2 / 3 : ℝ))) * (exp (((π / 4 : ℝ) : ℂ) * I) *
        cuspoidIntegral 4 ![0, (2 : ℝ) ^ (2 / 3 : ℝ) * x, 0, 0]).re := by
  set c : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hc_def
  have hc : 0 < c := by positivity
  set F : ℝ × ℝ → ℂ := fun p => foldRay (c * (3 * p.2 ^ 2 + x)) p.1 with hF
  have hFi := integrable_foldRay_prod c x hc
  have hswap := integral_integral_swap (f := fun r u => F (r, u)) hFi
  have hmarg : Integrable (fun u => ∫ r in Ioi (0 : ℝ), F (r, u)) (volume.restrict (Ioi 0)) :=
    hFi.integral_prod_right
  have h1 := (normSq_cuspoidIntegral_one_eq_integral x).2
  simp_rw [cuspoidIntegral_one_eq_two_re, ← hc_def] at h1
  rw [integral_complex_ofReal, ← ofReal_mul] at h1
  have h2 := ofReal_injective h1
  rw [← cuspoidIntegral_one_eq_two_re] at h2
  rw [h2]
  have hre : ∫ u in Ioi (0 : ℝ), 2 * (∫ r in Ioi (0 : ℝ), foldRay (c * (3 * u ^ 2 + x)) r).re =
      2 * (∫ u in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F (r, u)).re := by
    rw [integral_const_mul]
    congr 1
    exact integral_re hmarg
  have hinner : ∫ r in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), F (r, u) =
      (√(π / (3 * c)) : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I) / 2 *
        ∫ r in Ioi (0 : ℝ), ((r ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * foldRay (c * x) r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    simp only [hF]
    rw [integral_foldRay_gaussian hc x hr, show π / (3 * c * r) = π / (3 * c) / r by ring,
      Real.sqrt_div' _ hr.le, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
    push_cast
    ring
  rw [hre, ← hswap, hinner, integral_rpow_mul_foldRay]
  have h4 := cuspoidIntegral_four_eq (c * x)
  have hE : ∫ ρ in Ioi (0 : ℝ), foldRay (c * x) (ρ ^ 2) =
      exp (((π / 12 : ℝ) : ℂ) * I) / 2 * cuspoidIntegral 4 ![0, c * x, 0, 0] := by
    have hx : exp (((π / 12 : ℝ) : ℂ) * I) * exp (-(((π / 12 : ℝ) : ℂ) * I)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [h4]
    linear_combination (-(∫ ρ in Ioi (0 : ℝ), foldRay (c * x) (ρ ^ 2))) * hx
  rw [hE]
  have h46 : exp (((π / 6 : ℝ) : ℂ) * I) * exp (((π / 12 : ℝ) : ℂ) * I) =
      exp (((π / 4 : ℝ) : ℂ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have e : (√(π / (3 * c)) : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I) / 2 *
      (2 * (exp (((π / 12 : ℝ) : ℂ) * I) / 2 * cuspoidIntegral 4 ![0, c * x, 0, 0])) =
      ((√(π / (3 * c)) / 2 : ℝ) : ℂ) * (exp (((π / 4 : ℝ) : ℂ) * I) *
        cuspoidIntegral 4 ![0, c * x, 0, 0]) := by
    rw [← h46]; push_cast; ring
  rw [e, re_ofReal_mul]
  ring

/-- The right tail of `Ψ₄(0, w, 0, 0)`: `∫_0^S exp(i(t⁶ + wt²)) dt → Ψ₄(0, w, 0, 0)/2`. -/
private lemma tendsto_integral_cuspoid_four (w : ℝ) :
    Tendsto (fun S : ℝ => ∫ t in (0 : ℝ)..S, exp (I * ((t : ℂ) ^ 6 + (w : ℂ) * (t : ℂ) ^ 2)))
      atTop (𝓝 (cuspoidIntegral 4 ![0, w, 0, 0] / 2)) := by
  have hpot (t : ℝ) : exp (I * cuspoidPotential 4 (t : ℂ) ![0, w, 0, 0]) =
      exp (I * ((t : ℂ) ^ 6 + (w : ℂ) * (t : ℂ) ^ 2)) := by
    simp [cuspoidPotential, Fin.sum_univ_four]
  obtain ⟨u, v, hu, hv, huv⟩ := hasIntegralWholeLine_cuspoidIntegral 4 ![0, w, 0, 0]
  simp_rw [hpot] at hu hv
  have hneg : ∀ R : ℝ, ∫ t in R..0, exp (I * ((t : ℂ) ^ 6 + (w : ℂ) * (t : ℂ) ^ 2)) =
      ∫ t in (0 : ℝ)..(-R), exp (I * ((t : ℂ) ^ 6 + (w : ℂ) * (t : ℂ) ^ 2)) := by
    intro R
    have := intervalIntegral.integral_comp_neg (a := 0) (b := -R)
      (fun t : ℝ => exp (I * ((t : ℂ) ^ 6 + (w : ℂ) * (t : ℂ) ^ 2)))
    simp only [neg_neg, neg_zero, ofReal_neg, even_two.neg_pow,
      (by decide : Even 6).neg_pow] at this
    exact this.symm
  have hu' := hu.tendsto
  simp_rw [hneg] at hu'
  have huv' : u = v := tendsto_nhds_unique hu' (hv.tendsto.comp tendsto_neg_atBot_atTop)
  rw [← huv, huv', ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
  exact hv.tendsto

/-- The substitution `u = v²` in the partial integrals of 36.9.3. -/
private lemma integral_rpow_mul_cos_eq (x : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ u in (0 : ℝ)..R, u ^ (-(1 / 2) : ℝ) * Real.cos (2 * u * (x + u ^ 2) + π / 4) =
      2 * ∫ v in (0 : ℝ)..√R, Real.cos (2 * v ^ 6 + 2 * x * v ^ 2 + π / 4) := by
  have himg : (fun v : ℝ => v ^ 2) '' Ioo 0 √R = Ioo 0 R := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨v, ⟨hv0, hvR⟩, rfl⟩
      refine ⟨by positivity, ?_⟩
      calc v ^ 2 < √R ^ 2 := by gcongr
        _ = R := Real.sq_sqrt hR
    · rintro ⟨hu0, huR⟩
      exact ⟨√u, ⟨Real.sqrt_pos.mpr hu0, Real.sqrt_lt_sqrt hu0.le huR⟩, Real.sq_sqrt hu0.le⟩
  have hinj : InjOn (fun v : ℝ => v ^ 2) (Ioo 0 √R) := fun a ha b hb h =>
    (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).mp h
  have hd : ∀ v ∈ Ioo 0 √R, HasDerivWithinAt (fun v : ℝ => v ^ 2) (2 * v) (Ioo 0 √R) v :=
    fun v _ => by simpa using (hasDerivAt_pow 2 v).hasDerivWithinAt
  rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj,
    intervalIntegral.integral_of_le (Real.sqrt_nonneg R), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hv0 : 0 < v := hv.1
  simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp
  ring_nf

/-- The constant of 36.9.3: `√(8π/3) 2^{-1/6} = 2^{5/3} √(π/(3·2^{2/3}))` (both `2^{4/3}√(π/3)`). -/
private lemma const_normSq_improper :
    √(8 * π / 3) * (2 : ℝ) ^ (-(1 / 6) : ℝ) =
      (2 : ℝ) ^ (5 / 3 : ℝ) * √(π / (3 * (2 : ℝ) ^ (2 / 3 : ℝ))) := by
  have h8 : √(8 * π / 3) = (2 : ℝ) ^ (3 / 2 : ℝ) * √(π / 3) := by
    rw [show 8 * π / 3 = 8 * (π / 3) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_eq_rpow 8, show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hc : √(π / (3 * (2 : ℝ) ^ (2 / 3 : ℝ))) = √(π / 3) / (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show π / (3 * (2 : ℝ) ^ (2 / 3 : ℝ)) = π / 3 / (2 : ℝ) ^ (2 / 3 : ℝ) by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_eq_rpow ((2 : ℝ) ^ (2 / 3 : ℝ)),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h8, hc, mul_assoc, mul_comm (√(π / 3)), ← mul_assoc, ← Real.rpow_add (by norm_num),
    show (3 / 2 : ℝ) + -(1 / 6) = 5 / 3 - 1 / 3 by norm_num, Real.rpow_sub (by norm_num)]
  ring

/-- The partial integrals of 36.9.3 after `u = v²`, as rescaled partial integrals of the integrand
of `Ψ₄(0, 2^{2/3}x, 0, 0)`: with `λ = 2^{-1/6}`,
`∫_0^S cos(2v⁶ + 2xv² + π/4) dv = Re(e^{iπ/4} λ ∫_0^{S/λ} exp(i(t⁶ + 2^{2/3}xt²)) dt)`. -/
private lemma integral_cos_eq_re_scaled (x S : ℝ) :
    ∫ v in (0 : ℝ)..S, Real.cos (2 * v ^ 6 + 2 * x * v ^ 2 + π / 4) =
      (exp (((π / 4 : ℝ) : ℂ) * I) * (((2 : ℝ) ^ (-(1 / 6) : ℝ) : ℝ) *
        ∫ t in (0 : ℝ)..S / (2 : ℝ) ^ (-(1 / 6) : ℝ),
          exp (I * ((t : ℂ) ^ 6 + (((2 : ℝ) ^ (2 / 3 : ℝ) * x : ℝ) : ℂ) * (t : ℂ) ^ 2)))).re := by
  set lam : ℝ := (2 : ℝ) ^ (-(1 / 6) : ℝ) with hlam_def
  set c : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hc_def
  set E4 : ℂ := exp (((π / 4 : ℝ) : ℂ) * I)
  have hlam : 0 < lam := by positivity
  have hl6 : lam ^ 6 = 1 / 2 := by
    rw [hlam_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hl2 : 2 * lam ^ 2 = c := by
    rw [hlam_def, hc_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * 2 ^ ((-(1 / 6) : ℝ) * ((2 : ℕ) : ℝ)) = 2 ^ ((1 : ℝ) + (-(1 / 6)) * 2) by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; norm_num]
    norm_num
  set G : ℝ → ℂ := fun t => exp (I * ((t : ℂ) ^ 6 + ((c * x : ℝ) : ℂ) * (t : ℂ) ^ 2)) with hG
  set h : ℝ → ℂ := fun v => exp (I * (2 * (v : ℂ) ^ 6 + 2 * x * (v : ℂ) ^ 2)) with hh
  have hhG : ∀ t : ℝ, h (lam * t) = G t := fun t => by
    simp only [hh, hG]
    congr 2
    have e6 : ((lam : ℂ)) ^ 6 = 1 / 2 := by rw [← ofReal_pow, hl6]; push_cast; ring
    have e2 : 2 * (lam : ℂ) ^ 2 = c := by rw [← hl2]; push_cast; ring
    push_cast
    linear_combination (2 * (t : ℂ) ^ 6) * e6 + ((x : ℂ) * (t : ℂ) ^ 2) * e2
  have hscale : ∫ v in (0 : ℝ)..S, h v = lam * ∫ t in (0 : ℝ)..S / lam, G t := by
    simp_rw [← hhG]
    rw [intervalIntegral.integral_comp_mul_left h hlam.ne', mul_zero,
      mul_div_cancel₀ _ hlam.ne', real_smul, ← mul_assoc, ← ofReal_mul,
      mul_inv_cancel₀ hlam.ne', ofReal_one, one_mul]
  rw [← hscale, ← intervalIntegral.integral_const_mul]
  have hi : IntervalIntegrable (fun v => E4 * h v) volume 0 S :=
    (by simp only [hh]; fun_prop : Continuous fun v => E4 * h v).intervalIntegrable _ _
  rw [← reCLM_apply, ← (reCLM).intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [reCLM_apply, hh, E4, ← exp_add]
  rw [show ((π / 4 : ℝ) : ℂ) * I + I * (2 * (v : ℂ) ^ 6 + 2 * x * (v : ℂ) ^ 2) =
    ((2 * v ^ 6 + 2 * x * v ^ 2 + π / 4 : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]

/-- `|Ψ₁(x)|² = √(8π/3) ∫_0^∞ u^{-1/2} cos(2u(x + u²) + π/4) du` (DLMF 36.9.3), as an improper
integral (`∫_0^R → |Ψ₁(x)|²` as `R → ∞`; the integral is not absolutely convergent). -/
@[dlmf 36.9.E3]
theorem normSq_cuspoidIntegral_one_eq_improper (x : ℝ) :
    Tendsto (fun R : ℝ => Real.sqrt (8 * π / 3) *
        ∫ u in (0 : ℝ)..R, u ^ (-(1 / 2 : ℝ)) * Real.cos (2 * u * (x + u ^ 2) + π / 4))
      atTop (𝓝 (‖cuspoidIntegral 1 ![x]‖ ^ 2)) := by
  set lam : ℝ := (2 : ℝ) ^ (-(1 / 6) : ℝ) with hlam_def
  set c : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hc_def
  set E4 : ℂ := exp (((π / 4 : ℝ) : ℂ) * I)
  have hlam : 0 < lam := by positivity
  have htend : Tendsto (fun R : ℝ => √R / lam) atTop atTop :=
    (Real.tendsto_sqrt_atTop).atTop_div_const hlam
  have hlim0 := (((tendsto_integral_cuspoid_four (c * x)).comp htend).const_mul
    ((lam : ℂ))).const_mul E4
  have hlim := ((Complex.continuous_re.tendsto _).comp hlim0).const_mul (2 * √(8 * π / 3))
  have hval : 2 * √(8 * π / 3) * (E4 * (lam * (cuspoidIntegral 4 ![0, c * x, 0, 0] / 2))).re =
      ‖cuspoidIntegral 1 ![x]‖ ^ 2 := by
    rw [normSq_cuspoidIntegral_one_eq_re, ← hc_def, ← const_normSq_improper, ← hlam_def,
      show E4 * ((lam : ℂ) * (cuspoidIntegral 4 ![0, c * x, 0, 0] / 2)) =
        ((lam / 2 : ℝ) : ℂ) * (E4 * cuspoidIntegral 4 ![0, c * x, 0, 0]) by push_cast; ring,
      re_ofReal_mul]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [Function.comp_apply]
  rw [integral_rpow_mul_cos_eq x hR, integral_cos_eq_re_scaled]
  ring

/-- `|Ψ₂(x, y)|² = ∫_0^∞ (Ψ₁((4u³ + 2uy + x)/u^{1/3}) + Ψ₁((4u³ + 2uy - x)/u^{1/3})) du/u^{1/3}`
(DLMF 36.9.4). -/
@[dlmf 36.9.E4]
theorem normSq_cuspoidIntegral_two_eq_integral (x y : ℝ) :
    IntegrableOn (fun u : ℝ =>
        (cuspoidIntegral 1 ![(4 * u ^ 3 + 2 * u * y + x) / u ^ (1 / 3 : ℝ)] +
          cuspoidIntegral 1 ![(4 * u ^ 3 + 2 * u * y - x) / u ^ (1 / 3 : ℝ)]) /
          ((u ^ (1 / 3 : ℝ) : ℝ) : ℂ)) (Ioi 0) ∧
      ((‖cuspoidIntegral 2 ![x, y]‖ ^ 2 : ℝ) : ℂ) = ∫ u in Ioi (0 : ℝ),
        (cuspoidIntegral 1 ![(4 * u ^ 3 + 2 * u * y + x) / u ^ (1 / 3 : ℝ)] +
          cuspoidIntegral 1 ![(4 * u ^ 3 + 2 * u * y - x) / u ^ (1 / 3 : ℝ)]) /
          ((u ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
  sorry

/-- `|Ψ₂(x, y)|² = 2 ∫_0^∞ cos(2xu) Ψ₁(2u^{2/3}(y + 2u²)) du/u^{1/3}` (DLMF 36.9.5). -/
@[dlmf 36.9.E5]
theorem normSq_cuspoidIntegral_two_eq_integral_cos (x y : ℝ) :
    IntegrableOn (fun u : ℝ => ((Real.cos (2 * x * u) / u ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        cuspoidIntegral 1 ![2 * u ^ (2 / 3 : ℝ) * (y + 2 * u ^ 2)]) (Ioi 0) ∧
      ((‖cuspoidIntegral 2 ![x, y]‖ ^ 2 : ℝ) : ℂ) = 2 * ∫ u in Ioi (0 : ℝ),
        ((Real.cos (2 * x * u) / u ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
          cuspoidIntegral 1 ![2 * u ^ (2 / 3 : ℝ) * (y + 2 * u ^ 2)] := by
  sorry

/-- `|Ψ₃(x, y, z)|² = 2^{4/5} ∫_{-∞}^{∞} Ψ₃(2^{4/5}(x + 2uy + 3u²z + 5u⁴), 0, 2^{2/5}(z + 10u²)) du`
(DLMF 36.9.6). -/
@[dlmf 36.9.E6]
theorem normSq_cuspoidIntegral_three_eq_integral (x y z : ℝ) :
    Integrable (fun u : ℝ => cuspoidIntegral 3
        ![(2 : ℝ) ^ (4 / 5 : ℝ) * (x + 2 * u * y + 3 * u ^ 2 * z + 5 * u ^ 4), 0,
          (2 : ℝ) ^ (2 / 5 : ℝ) * (z + 10 * u ^ 2)]) ∧
      ((‖cuspoidIntegral 3 ![x, y, z]‖ ^ 2 : ℝ) : ℂ) = (((2 : ℝ) ^ (4 / 5 : ℝ) : ℝ) : ℂ) *
        ∫ u : ℝ, cuspoidIntegral 3
          ![(2 : ℝ) ^ (4 / 5 : ℝ) * (x + 2 * u * y + 3 * u ^ 2 * z + 5 * u ^ 4), 0,
            (2 : ℝ) ^ (2 / 5 : ℝ) * (z + 10 * u ^ 2)] := by
  sorry

/-- `|Ψ₃(x, y, z)|² = (2^{7/4}/5^{1/4}) ∫_0^∞ Re(e^{2iu(u⁴ + zu² + x)}
  Ψ₂((2^{7/4}/5^{1/4}) y u^{3/4}, √(2u/5)(3z + 10u²))) du/u^{1/4}` (DLMF 36.9.7). -/
@[dlmf 36.9.E7]
theorem normSq_cuspoidIntegral_three_eq_integral_re (x y z : ℝ) :
    IntegrableOn (fun u : ℝ => (exp (2 * I * u * (u ^ 4 + z * u ^ 2 + x)) * cuspoidIntegral 2
        ![(2 : ℝ) ^ (7 / 4 : ℝ) / (5 : ℝ) ^ (1 / 4 : ℝ) * y * u ^ (3 / 4 : ℝ),
          Real.sqrt (2 * u / 5) * (3 * z + 10 * u ^ 2)]).re / u ^ (1 / 4 : ℝ)) (Ioi 0) ∧
      ‖cuspoidIntegral 3 ![x, y, z]‖ ^ 2 = (2 : ℝ) ^ (7 / 4 : ℝ) / (5 : ℝ) ^ (1 / 4 : ℝ) *
        ∫ u in Ioi (0 : ℝ), (exp (2 * I * u * (u ^ 4 + z * u ^ 2 + x)) * cuspoidIntegral 2
          ![(2 : ℝ) ^ (7 / 4 : ℝ) / (5 : ℝ) ^ (1 / 4 : ℝ) * y * u ^ (3 / 4 : ℝ),
            Real.sqrt (2 * u / 5) * (3 * z + 10 * u ^ 2)]).re / u ^ (1 / 4 : ℝ) := by
  sorry

/-- `|Ψ^{(H)}(x, y, z)|² = 8π²(2/9)^{1/3} ∫∫ Ai((4/3)^{1/3}(x + zv + 3u²))
  Ai((4/3)^{1/3}(y + zu + 3v²)) du dv` over `ℝ²` (DLMF 36.9.8). -/
@[dlmf 36.9.E8]
theorem normSq_hyperbolicUmbilicIntegral_eq_integral (x y z : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
        Airy.airyAi (((4 / 3 : ℝ) ^ (1 / 3 : ℝ) * (x + z * p.2 + 3 * p.1 ^ 2) : ℝ) : ℂ) *
          Airy.airyAi (((4 / 3 : ℝ) ^ (1 / 3 : ℝ) * (y + z * p.1 + 3 * p.2 ^ 2) : ℝ) : ℂ)) ∧
      ((‖hyperbolicUmbilicIntegral x y z‖ ^ 2 : ℝ) : ℂ) =
        8 * (π : ℂ) ^ 2 * (((2 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ∫ p : ℝ × ℝ,
          Airy.airyAi (((4 / 3 : ℝ) ^ (1 / 3 : ℝ) * (x + z * p.2 + 3 * p.1 ^ 2) : ℝ) : ℂ) *
            Airy.airyAi (((4 / 3 : ℝ) ^ (1 / 3 : ℝ) * (y + z * p.1 + 3 * p.2 ^ 2) : ℝ) : ℂ) := by
  sorry

/-- `|Ψ^{(E)}(x, y, z)|² = (8π²/3^{2/3}) ∫_0^∞ ∫_0^{2π} Re(Ai(3^{-1/3}(x + iy + 2zue^{iθ} +
  3u²e^{-2iθ})) Bi(3^{-1/3}(x - iy + 2zue^{-iθ} + 3u²e^{2iθ}))) u dθ du` (DLMF 36.9.9), as the
iterated integral: inner integral over `θ ∈ [0, 2π]`, outer integral over `u` as the limit of
`∫_0^R` as `R → ∞`. -/
@[dlmf 36.9.E9]
theorem normSq_ellipticUmbilicIntegral_eq_integral (x y z : ℝ) :
    Tendsto (fun R : ℝ => 8 * π ^ 2 / (3 : ℝ) ^ (2 / 3 : ℝ) * ∫ u in (0 : ℝ)..R,
        (∫ θ in (0 : ℝ)..2 * π,
          (Airy.airyAi ((((3 : ℝ) ^ (1 / 3 : ℝ))⁻¹ : ℝ) * (x + I * y +
              2 * z * u * exp (I * θ) + 3 * u ^ 2 * exp (-2 * I * θ))) *
            Airy.airyBi ((((3 : ℝ) ^ (1 / 3 : ℝ))⁻¹ : ℝ) * (x - I * y +
              2 * z * u * exp (-I * θ) + 3 * u ^ 2 * exp (2 * I * θ)))).re) * u)
      atTop (𝓝 (‖ellipticUmbilicIntegral x y z‖ ^ 2)) := by
  sorry

end DLMF.CoalescingSaddles
