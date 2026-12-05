/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Framework
public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import DLMF.Airy.Basic.Definitions
import DLMF.CoalescingSaddles.CanonicalIntegrals.CubicAiryRotation
import DLMF.CoalescingSaddles.CanonicalIntegrals.PearceyBessel
import DLMF.CoalescingSaddles.CanonicalIntegrals.HyperbolicUmbilicGaussianReduction
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContoursAndSymmetries
import DLMF.Airy.IntegralRepresentations.Oscillatory
import Mathlib.Analysis.Complex.HasPrimitives
import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.Finiteness.Prod
import DLMF.Airy.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import DLMF.CoalescingSaddles.Scaling

/-!
# Contour rotation and one-dimensional forms of the canonical integrals

Contour rotation for the cuspoids and one-dimensional representations of the umbilic integrals.

## Main results

* `hasIntegralWholeLine_cuspoidIntegral`: `∫_{-∞}^{∞} exp(iΦ_K(t; x)) dt` converges to `Ψ_K(x)`
  (DLMF 36.2.4).
* `hasIteratedIntegral_hyperbolicUmbilicIntegral`, `hasIteratedIntegral_ellipticUmbilicIntegral`:
  the umbilic integrals as iterated improper integrals (DLMF 36.2.5).
* `hasIntegralWholeLine_cuspoidDiffraction`, `hasIteratedIntegral_hyperbolicUmbilicDiffraction`,
  `hasIteratedIntegral_ellipticUmbilicDiffraction`: the diffraction catastrophes for `k > 0`
  (DLMF 36.2.10, 36.2.11).
* `ellipticUmbilicIntegral_eq_contour`, `ellipticUmbilicIntegral_eq_airy`: single-integral
  representations of `Ψ^{(E)}` (DLMF 36.2.6, 36.2.7).
* `hyperbolicUmbilicIntegral_eq_airy`: the fold-Airy representation of `Ψ^{(H)}` (DLMF 36.2.9).

-/

public noncomputable section

open Complex MeasureTheory Set Filter

open scoped Real Topology ComplexConjugate

open DLMF.Core

namespace DLMF.CoalescingSaddles

/-! ### Agreement with the oscillatory integrals of DLMF (§36.2(i)) -/

/-! #### Contour rotation for the cuspoids (36.2.4, 36.2.10) -/

/-- Powers of a point `R e^{iy}` on a circle. -/
private lemma ofReal_mul_exp_pow (R y : ℝ) (j : ℕ) :
    ((R : ℂ) * exp (y * I)) ^ j = ((R ^ j : ℝ) : ℂ) * exp (((j * y : ℝ) : ℂ) * I) := by
  rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf

/-- `Im (R e^{iy})^j = R^j sin(jy)`. -/
private lemma im_ofReal_mul_exp_pow (R y : ℝ) (j : ℕ) :
    (((R : ℂ) * exp (y * I)) ^ j).im = R ^ j * Real.sin (j * y) := by
  rw [ofReal_mul_exp_pow, im_ofReal_mul, exp_ofReal_mul_I_im]

/-- Lower bound for `Im Φ_K` on the circle of radius `R`, `y ≥ 0`. -/
private lemma le_im_cuspoidPotential_arc (K : ℕ) (x : Fin K → ℝ) {R y : ℝ}
    (hR : 0 ≤ R) (hy : 0 ≤ y) :
    R ^ (K + 2) * Real.sin (((K + 2 : ℕ) : ℝ) * y) -
        ((K + 2 : ℕ) : ℝ) * y * ((∑ m, |x m|) * (1 + R ^ K)) ≤
      (cuspoidPotential K ((R : ℂ) * exp (y * I)) x).im := by
  rw [cuspoidPotential, add_im, im_sum, im_ofReal_mul_exp_pow]
  have hterm : ∀ m : Fin K, -(((K + 2 : ℕ) : ℝ) * y * (|x m| * (1 + R ^ K))) ≤
      (((x m : ℝ) : ℂ) * ((R : ℂ) * exp (y * I)) ^ ((m : ℕ) + 1)).im := by
    intro m
    rw [im_ofReal_mul, im_ofReal_mul_exp_pow]
    have h3 := pow_le_one_add_pow R hR (show (m : ℕ) + 1 ≤ K from m.isLt)
    have hs : |Real.sin (((m : ℕ) + 1 : ℕ) * y)| ≤ ((K + 2 : ℕ) : ℝ) * y := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_of_nonneg (by positivity)]
      have : (((m : ℕ) + 1 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (m : ℕ) + 1 ≤ K + 2)
      exact mul_le_mul_of_nonneg_right this hy
    have habs : |x m * (R ^ ((m : ℕ) + 1) * Real.sin (((m : ℕ) + 1 : ℕ) * y))| ≤
        ((K + 2 : ℕ) : ℝ) * y * (|x m| * (1 + R ^ K)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hR _)]
      calc |x m| * (R ^ ((m : ℕ) + 1) * |Real.sin (((m : ℕ) + 1 : ℕ) * y)|) ≤
            |x m| * ((1 + R ^ K) * (((K + 2 : ℕ) : ℝ) * y)) := by
            gcongr
        _ = _ := by ring
    linarith [neg_abs_le (x m * (R ^ ((m : ℕ) + 1) * Real.sin (((m : ℕ) + 1 : ℕ) * y)))]
  have := Finset.sum_le_sum (fun m (_ : m ∈ Finset.univ) => hterm m)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at this
  linarith

/-- Lower bound `Im Φ_K(R e^{iy}) ≥ (R²/π) y` on the arc `0 ≤ y ≤ π/(2(K+2))` for large `R`. -/
private lemma mul_le_im_cuspoidPotential_arc (K : ℕ) (x : Fin K → ℝ) {R y : ℝ} (hR : 1 ≤ R)
    (hRC : 2 * π * (∑ m, |x m|) ≤ R ^ 2) (hy : 0 ≤ y) (hyθ : y ≤ cuspoidAngle K) :
    R ^ 2 / π * y ≤ (cuspoidPotential K ((R : ℂ) * exp (y * I)) x).im := by
  have h := le_im_cuspoidPotential_arc K x (by linarith : (0 : ℝ) ≤ R) hy
  set C := ∑ m, |x m|
  set n : ℝ := ((K + 2 : ℕ) : ℝ) with hn
  have hn2 : 2 ≤ n := by rw [hn]; push_cast; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
  have hpi := Real.pi_pos
  have hny : n * y ≤ π / 2 := by
    have := add_two_mul_cuspoidAngle K
    rw [hn]; push_cast
    calc ((K : ℝ) + 2) * y ≤ ((K : ℝ) + 2) * cuspoidAngle K := by
          gcongr
      _ = π / 2 := this
  have hsin := Real.mul_le_sin (by positivity) hny
  have hRK : 1 ≤ R ^ K := one_le_pow₀ hR
  have hpow : R ^ (K + 2) = R ^ K * R ^ 2 := pow_add _ _ _
  -- R^(K+2) sin(n y) ≥ R^K R^2 (2/π) n y
  have h1 : R ^ (K + 2) * (2 / π * (n * y)) ≤ R ^ (K + 2) * Real.sin (n * y) :=
    mul_le_mul_of_nonneg_left hsin (by positivity)
  have h2 : n * y * (C * (1 + R ^ K)) ≤ n * y * (C * (2 * R ^ K)) := by
    gcongr; linarith
  have hny0 : 0 ≤ n * y := by positivity
  have key : R ^ 2 / π * y ≤ R ^ (K + 2) * (2 / π * (n * y)) - n * y * (C * (2 * R ^ K)) := by
    rw [hpow]
    have e : R ^ K * R ^ 2 * (2 / π * (n * y)) - n * y * (C * (2 * R ^ K)) =
        n * y * R ^ K * (2 * R ^ 2 / π - 2 * C) := by ring
    rw [e]
    have hC' : C ≤ R ^ 2 / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hb : R ^ 2 / π ≤ 2 * R ^ 2 / π - 2 * C := by
      have : R ^ 2 / (2 * π) * 2 = R ^ 2 / π := by field_simp
      have : 2 * R ^ 2 / π = R ^ 2 / π + R ^ 2 / π := by ring
      nlinarith
    have hy' : R ^ 2 / π * y ≤ n * y * R ^ K * (R ^ 2 / π) := by
      have : y ≤ n * y * R ^ K := by nlinarith
      nlinarith [div_nonneg (sq_nonneg R) hpi.le]
    calc R ^ 2 / π * y ≤ n * y * R ^ K * (R ^ 2 / π) := hy'
      _ ≤ _ := by gcongr
  linarith

/-- Jordan-type bound for the arc `0 ≤ arg t ≤ π/(2(K+2))`, `|t| = R`, phase `κ > 0`. -/
private lemma norm_integral_cuspoidPotential_arc_le (K : ℕ) (x : Fin K → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {R : ℝ} (hR : 1 ≤ R)
    (hRC : 2 * π * (∑ m, |x m|) ≤ R ^ 2) :
    ‖∫ y in (0 : ℝ)..cuspoidAngle K, I * R * exp (y * I) *
        exp (I * κ * cuspoidPotential K ((R : ℂ) * exp (y * I)) x)‖ ≤ π / (κ * R) := by
  have hR0 : 0 < R := by linarith
  have hθ : 0 ≤ cuspoidAngle K := by unfold cuspoidAngle; positivity
  set a := κ * (R ^ 2 / π) with ha
  have ha0 : 0 < a := by positivity
  have hbound : ∀ y ∈ Ioc (0 : ℝ) (cuspoidAngle K),
      ‖I * R * exp (y * I) * exp (I * κ * cuspoidPotential K ((R : ℂ) * exp (y * I)) x)‖ ≤
        R * Real.exp (-(a * y)) := by
    intro y hy
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      norm_exp_ofReal_mul_I, mul_one, norm_exp, abs_of_pos hR0]
    gcongr
    have hre : (I * κ * cuspoidPotential K ((R : ℂ) * exp (y * I)) x).re =
        -κ * (cuspoidPotential K ((R : ℂ) * exp (y * I)) x).im := by
      simp [mul_re, mul_im]
    rw [hre]
    have := mul_le_im_cuspoidPotential_arc K x hR hRC hy.1.le hy.2
    rw [ha]; nlinarith
  calc _ ≤ ∫ y in (0 : ℝ)..cuspoidAngle K, R * Real.exp (-(a * y)) :=
        intervalIntegral.norm_integral_le_of_norm_le hθ
          (Eventually.of_forall hbound) (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = R * ∫ y in (0 : ℝ)..cuspoidAngle K, Real.exp (-(a * y)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ R * (1 / a) := by gcongr; exact DLMF.Airy.IntegralRepresentation.integral_exp_neg_le ha0 _
    _ = π / (κ * R) := by rw [ha]; field_simp

/-- An entire function has an entire primitive. -/
lemma exists_hasDerivAt_primitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ G : ℂ → ℂ, ∀ t, HasDerivAt G (f t) t := by
  obtain ⟨g, hg⟩ := hf.isExactOn_univ
  exact ⟨g, fun t => hg t (mem_univ t)⟩

/-- The right tail: `∫₀^R exp(iκΦ_K(t; x)) dt` tends to the integral over the rotated ray
`arg t = π/(2(K+2))` (Cauchy's theorem on the sector and the Jordan-type arc bound). -/
private lemma tendsto_intervalIntegral_cuspoidPotential_atTop (K : ℕ) (x : Fin K → ℝ)
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, exp (I * κ * cuspoidPotential K t x)) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), cuspoidContourDir K r *
        exp (I * κ * cuspoidPotential K (cuspoidContour K r) x))) := by
  set f : ℂ → ℂ := fun w => exp (I * κ * cuspoidPotential K w x) with hf
  have hfc : Continuous f := by
    rw [hf]; exact continuous_exp.comp (continuous_const.mul (continuous_cuspoidPotential K x))
  obtain ⟨G, hG⟩ := exists_hasDerivAt_primitive (f := f)
      (by rw [hf]; unfold cuspoidPotential; fun_prop)
  set u := exp ((cuspoidAngle K : ℂ) * I) with hu
  have hsplit : ∀ R : ℝ, ∫ t in (0 : ℝ)..R, f t =
      (∫ r in (0 : ℝ)..R, u * f (r * u)) -
        ∫ y in (0 : ℝ)..cuspoidAngle K, I * R * exp (y * I) * f (R * exp (y * I)) := by
    intro R
    have h1 := DLMF.Airy.IntegralRepresentation.integral_segment hG hfc 1 0 R
    have h2 := DLMF.Airy.IntegralRepresentation.integral_segment hG hfc u 0 R
    have h3 := DLMF.Airy.IntegralRepresentation.integral_arc hG hfc R 0 (cuspoidAngle K)
    simp only [one_mul, mul_one, ofReal_zero, zero_mul] at h1 h2 h3
    rw [h1, h2, h3, exp_zero, mul_one]
    ring
  have hint0 := (integrable_cuspoidIntegrand K x hκ).integrableOn (s := Ioi 0)
  have heq : EqOn (fun r : ℝ => cuspoidContourDir K r *
      exp (I * κ * cuspoidPotential K (cuspoidContour K r) x)) (fun r : ℝ => u * f (r * u))
      (Ioi 0) := by
    intro r hr
    simp only [hf, cuspoidContour, cuspoidContourDir_of_nonneg K (le_of_lt hr), hu]
  have hint : IntegrableOn (fun r : ℝ => u * f (r * u)) (Ioi 0) :=
    hint0.congr_fun heq measurableSet_Ioi
  have hseg := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  rw [← setIntegral_congr_fun measurableSet_Ioi heq] at hseg
  have harc : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..cuspoidAngle K,
      I * R * exp (y * I) * f (R * exp (y * I))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => π / κ * R⁻¹) ?_
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (π / κ))
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * π * (∑ m, |x m|) + 1)]
      with R hR hR'
    have hb := norm_integral_cuspoidPotential_arc_le K x hκ hR (by nlinarith [Real.pi_pos])
    calc _ ≤ π / (κ * R) := by simpa only [hf] using hb
      _ = π / κ * R⁻¹ := by field_simp
  have := hseg.sub harc
  rw [sub_zero] at this
  refine this.congr fun R => ?_
  simp only [id]
  rw [hsplit R]

/-- Conjugation commutes with interval integrals. -/
private lemma intervalIntegral_conj_eq_conj_intervalIntegral (f : ℝ → ℂ) (a b : ℝ) :
    ∫ t in a..b, conj (f t) = conj (∫ t in a..b, f t) := by
  simp only [intervalIntegral, map_sub, integral_conj]

/-- The left tail: `∫_R^0 exp(iκΦ_K(t; x)) dt` tends, as `R → -∞`, to the integral over the
rotated left ray of the contour of `cuspoidIntegral`. -/
private lemma tendsto_intervalIntegral_cuspoidPotential_atBot (K : ℕ) (x : Fin K → ℝ)
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun R : ℝ => ∫ t in R..0, exp (I * κ * cuspoidPotential K t x)) atBot
      (𝓝 (∫ r in Iic (0 : ℝ), cuspoidContourDir K r *
        exp (I * κ * cuspoidPotential K (cuspoidContour K r) x))) := by
  have hneg : ∀ R : ℝ, ∫ t in R..0, exp (I * κ * cuspoidPotential K t x) =
      ∫ t in (0 : ℝ)..(-R), exp (I * κ * cuspoidPotential K (-(t : ℂ)) x) := by
    intro R
    have := intervalIntegral.integral_comp_neg (a := 0) (b := -R)
      (fun t : ℝ => exp (I * κ * cuspoidPotential K t x))
    simp only [neg_neg, neg_zero, ofReal_neg] at this
    exact this.symm
  have hL := integral_comp_neg_Ioi 0 (fun r => cuspoidContourDir K r *
      exp (I * κ * cuspoidPotential K (cuspoidContour K r) x))
  rw [neg_zero] at hL
  rw [← hL]
  simp_rw [hneg]
  refine Tendsto.comp (g := fun S : ℝ => ∫ t in (0 : ℝ)..S,
    exp (I * κ * cuspoidPotential K (-(t : ℂ)) x)) ?_ tendsto_neg_atBot_atTop
  by_cases hK : Even K
  · have h := tendsto_intervalIntegral_cuspoidPotential_atTop K
        (fun m => (-1) ^ ((m : ℕ) + 1) * x m) hκ
    simp_rw [cuspoidPotential_neg_of_even hK]
    convert h using 2
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [cuspoidContour, cuspoidContourDir_of_even hK, ofReal_neg, neg_mul]
    rw [cuspoidPotential_neg_of_even hK]
  · have h := tendsto_intervalIntegral_cuspoidPotential_atTop K (fun m => (-1) ^ (m : ℕ) * x m) hκ
    have h' := ((continuous_conj).tendsto _).comp h
    rw [Function.comp_def] at h'
    have hfun : ∀ S : ℝ, ∫ t in (0 : ℝ)..S, exp (I * κ * cuspoidPotential K (-(t : ℂ)) x) =
        conj (∫ t in (0 : ℝ)..S, exp (I * κ *
          cuspoidPotential K (t : ℂ) (fun m => (-1) ^ (m : ℕ) * x m))) := by
      intro S
      rw [← intervalIntegral_conj_eq_conj_intervalIntegral]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← exp_conj, map_mul, map_mul, conj_I, conj_ofReal, conj_cuspoidPotential, conj_ofReal,
        cuspoidPotential_neg_of_odd hK]
      ring_nf
    simp_rw [hfun]
    convert h' using 2
    rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have hd : conj (cuspoidContourDir K r) = cuspoidContourDir K (-r) := by
      rw [cuspoidContourDir_of_nonneg K hr.le,
          cuspoidContourDir_of_odd_of_neg hK (by linarith), ← exp_conj]
      congr 1; simp [conj_ofReal]
    rw [map_mul, ← exp_conj, map_mul, map_mul, conj_I, conj_ofReal, conj_cuspoidPotential, hd]
    have hc : conj (cuspoidContour K r) = -cuspoidContour K (-r) := by
      rw [cuspoidContour, map_mul, conj_ofReal, hd, cuspoidContour]; push_cast; ring
    have hx : (fun m : Fin K => (-1 : ℝ) ^ (m : ℕ) * ((-1) ^ (m : ℕ) * x m)) = x := by
      funext m; rw [← mul_assoc, ← mul_pow]; simp
    rw [hc, cuspoidPotential_neg_of_odd hK, hx]
    ring_nf

/-- The improper real integral `∫ exp(iκΦ_K(t; x)) dt` converges (both tails) to the
rotated-contour integral, for every phase `κ > 0`. -/
private lemma hasIntegralWholeLine_exp_cuspoidPotential (K : ℕ) (x : Fin K → ℝ)
    {κ : ℝ} (hκ : 0 < κ) :
    HasIntegralWholeLine (fun t : ℝ => exp (I * κ * cuspoidPotential K t x))
      (∫ r : ℝ, cuspoidContourDir K r *
        exp (I * κ * cuspoidPotential K (cuspoidContour K r) x)) := by
  have hint := integrable_cuspoidIntegrand K x hκ
  have hc : Continuous (fun t : ℝ => exp (I * κ * cuspoidPotential K t x)) := by
    unfold cuspoidPotential
    fun_prop
  exact ⟨_, _, ⟨fun R _ => hc.intervalIntegrable R 0,
        tendsto_intervalIntegral_cuspoidPotential_atBot K x hκ⟩,
    ⟨fun R _ => hc.intervalIntegrable 0 R, tendsto_intervalIntegral_cuspoidPotential_atTop K x hκ⟩,
    intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn⟩

/-- A constant factor passes through an improper whole-line integral. -/
private lemma hasIntegralWholeLine_const_mul {f : ℝ → ℂ} {v : ℂ} (c : ℂ)
    (h : HasIntegralWholeLine f v) : HasIntegralWholeLine (fun t => c * f t) (c * v) := by
  obtain ⟨u, w, hu, hw, huw⟩ := h
  refine ⟨c * u, c * w, ?_, ?_, by rw [← huw]; ring⟩
  · refine ⟨fun _ hR => (hu.intervalIntegrable hR).const_mul c, ?_⟩
    simp_rw [intervalIntegral.integral_const_mul]
    exact hu.tendsto.const_mul c
  · refine ⟨fun _ hR => (hw.intervalIntegrable hR).const_mul c, ?_⟩
    simp_rw [intervalIntegral.integral_const_mul]
    exact hw.tendsto.const_mul c

/-- The improper real integral `∫_{-∞}^{∞} exp(iΦ_K(t; x)) dt` converges (both tails separately)
to the rotated-contour integral `Ψ_K(x)` (DLMF 36.2.4; contour rotation, Jordan's lemma). -/
@[dlmf 36.2.E4]
theorem hasIntegralWholeLine_cuspoidIntegral (K : ℕ) (x : Fin K → ℝ) :
    HasIntegralWholeLine (fun t : ℝ => exp (I * cuspoidPotential K t x))
      (cuspoidIntegral K x) := by
  simpa [cuspoidIntegral] using hasIntegralWholeLine_exp_cuspoidPotential K x one_pos

/-- A translation of the variable leaves a convergent improper whole-line integral unchanged. -/
private lemma hasIntegralWholeLine_comp_add_right {f : ℝ → ℂ} {v : ℂ} (h : HasIntegralWholeLine f v)
    (c : ℝ) : HasIntegralWholeLine (fun s => f (s + c)) v := by
  obtain ⟨u, w, hu, hw, hsum⟩ := h
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    have h0 : ∀ a : ℝ, IntervalIntegrable f volume 0 a := fun a => by
      rcases le_total 0 a with ha | ha
      · exact hw.intervalIntegrable ha
      · exact (hu.intervalIntegrable ha).symm
    exact fun a b => (h0 a).symm.trans (h0 b)
  refine ⟨u + ∫ s in (0 : ℝ)..c, f s, (∫ s in c..0, f s) + w, ⟨fun R _ => ?_, ?_⟩,
    ⟨fun R _ => ?_, ?_⟩, ?_⟩
  · simpa using (hint (R + c) (0 + c)).comp_add_right c
  · simp_rw [intervalIntegral.integral_comp_add_right f c, zero_add]
    have ht := hu.tendsto.comp (tendsto_atBot_add_const_right _ c tendsto_id)
    refine (ht.add_const (∫ s in (0 : ℝ)..c, f s)).congr' (Eventually.of_forall fun R => ?_)
    simp only [Function.comp_apply, id]
    exact intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  · simpa using (hint (0 + c) (R + c)).comp_add_right c
  · simp_rw [intervalIntegral.integral_comp_add_right f c, zero_add]
    have ht := hw.tendsto.comp (tendsto_atTop_add_const_right _ c tendsto_id)
    refine (ht.const_add (∫ s in c..0, f s)).congr' (Eventually.of_forall fun R => ?_)
    simp only [Function.comp_apply, id]
    exact intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  · rw [← hsum, intervalIntegral.integral_symm c 0]
    ring

/-- The inner integral of DLMF 36.2.5 for `U = E`: for each real `t` the improper integral
`∫_{-∞}^{∞} exp(iΦ^{(E)}(s, t; x, y, z)) ds` converges, to
`exp(i(2z³/27 - xz/3 + 2zt² + yt)) Ψ₁(x - 3t² - z²/3)` (complete the cube with
`s = σ - z/3`). -/
private lemma hasIntegralWholeLine_ellipticUmbilicPotential_inner (x y z t : ℝ) :
    HasIntegralWholeLine (fun s : ℝ => exp (I * ellipticUmbilicPotential s t x y z))
      (exp (I * (2 / 27 * (z : ℂ) ^ 3 - 1 / 3 * x * z + 2 * z * t ^ 2 + y * t)) *
        cuspoidIntegral 1 ![x - 3 * t ^ 2 - z ^ 2 / 3]) := by
  have h := hasIntegralWholeLine_const_mul
    (exp (I * (2 / 27 * (z : ℂ) ^ 3 - 1 / 3 * x * z + 2 * z * t ^ 2 + y * t)))
    (hasIntegralWholeLine_comp_add_right
      (hasIntegralWholeLine_cuspoidIntegral 1 ![x - 3 * t ^ 2 - z ^ 2 / 3]) (z / 3))
  convert h using 2 with s
  rw [← exp_add]
  congr 1
  simp only [cuspoidPotential, ellipticUmbilicPotential, Fin.sum_univ_one, Matrix.cons_val_zero,
    Fin.val_zero, Nat.zero_add, pow_one]
  push_cast
  ring

/-- DLMF 36.2.5 for `U = E` as an iterated improper integral: for each real `t` the inner
`s`-integral converges, and the outer `t`-integral of the result converges to `Ψ^{(E)}(x)`. -/
@[dlmf 36.2.E5]
theorem hasIteratedIntegral_ellipticUmbilicIntegral (x y z : ℝ) :
    ∃ g : ℝ → ℂ, (∀ t : ℝ, HasIntegralWholeLine
        (fun s : ℝ => exp (I * ellipticUmbilicPotential s t x y z)) (g t)) ∧
      HasIntegralWholeLine g (ellipticUmbilicIntegral x y z) := by
  sorry

/-- The diffraction catastrophe at `k = 1` is the canonical integral. -/
@[simp] theorem cuspoidDiffraction_one (K : ℕ) (x : Fin K → ℝ) :
    cuspoidDiffraction K x 1 = cuspoidIntegral K x := by
  simp [cuspoidDiffraction, cuspoidIntegral]

/-- The umbilic diffraction catastrophes at `k = 1` are the canonical integrals. -/
@[simp] theorem hyperbolicUmbilicDiffraction_one (x y z : ℝ) :
    hyperbolicUmbilicDiffraction x y z 1 = hyperbolicUmbilicIntegral x y z := by
  simp [hyperbolicUmbilicDiffraction, hyperbolicUmbilicIntegral]

/-- The elliptic umbilic diffraction catastrophe at `k = 1` is the canonical integral. -/
@[simp] theorem ellipticUmbilicDiffraction_one (x y z : ℝ) :
    ellipticUmbilicDiffraction x y z 1 = ellipticUmbilicIntegral x y z := by
  simp [ellipticUmbilicDiffraction, ellipticUmbilicIntegral]

/-- The improper integral `√k ∫ exp(ikΦ_K(t; x)) dt` converges to `Ψ_K(x; k)` for `k > 0`
(DLMF 36.2.10). -/
@[dlmf 36.2.E10]
theorem hasIntegralWholeLine_cuspoidDiffraction (K : ℕ) (x : Fin K → ℝ) {k : ℝ} (hk : 0 < k) :
    HasIntegralWholeLine (fun t : ℝ => (Real.sqrt k : ℂ) * exp (I * k * cuspoidPotential K t x))
      (cuspoidDiffraction K x k) :=
  hasIntegralWholeLine_const_mul _ (hasIntegralWholeLine_exp_cuspoidPotential K x hk)

/-- Scaling the real argument by a positive factor scales both improper tails by its inverse. -/
private lemma hasIntegralWholeLine_comp_pos_mul {f : ℝ → ℂ} {v : ℂ} {r : ℝ} (hr : 0 < r)
    (h : HasIntegralWholeLine f v) :
    HasIntegralWholeLine (fun t => f (r * t)) (((r⁻¹ : ℝ) : ℂ) * v) := by
  obtain ⟨u, w, hu, hw, hsum⟩ := h
  refine ⟨(r⁻¹ : ℝ) * u, (r⁻¹ : ℝ) * w, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    by rw [← mul_add, hsum]⟩
  · intro R hR
    have hi := (hu.intervalIntegrable (mul_nonpos_of_nonneg_of_nonpos hr.le hR)).comp_mul_left
      (c := r)
    simpa only [mul_div_cancel_left₀ _ hr.ne', zero_div] using hi
  · have ht := (hu.tendsto.comp (tendsto_id.const_mul_atBot hr)).const_mul
      ((r⁻¹ : ℝ) : ℂ)
    simp_rw [intervalIntegral.integral_comp_mul_left f hr.ne', mul_zero, Complex.real_smul]
    exact ht
  · intro R hR
    have hi := (hw.intervalIntegrable (mul_nonneg hr.le hR)).comp_mul_left (c := r)
    simpa only [mul_div_cancel_left₀ _ hr.ne', zero_div] using hi
  · have ht := (hw.tendsto.comp (tendsto_id.const_mul_atTop hr)).const_mul
      ((r⁻¹ : ℝ) : ℂ)
    simp_rw [intervalIntegral.integral_comp_mul_left f hr.ne', mul_zero, Complex.real_smul]
    exact ht

/-- The elliptic umbilic potential scales by the cube of a dilation when the coordinates
`x, y, z` are scaled by its second, second and first powers. -/
private lemma ellipticUmbilicPotential_scale (r x y z : ℝ) (s t : ℂ) :
    ellipticUmbilicPotential ((r : ℂ) * s) ((r : ℂ) * t) (r ^ 2 * x) (r ^ 2 * y) (r * z) =
      (r : ℂ) ^ 3 * ellipticUmbilicPotential s t x y z := by
  simp only [ellipticUmbilicPotential]
  push_cast
  ring

/-- `Ψ^{(E)}(x; r³) = r Ψ^{(E)}(r²x, r²y, rz)` for `r > 0` (the scaling law 36.6.1). -/
private lemma ellipticUmbilicDiffraction_eq_scaled (x y z : ℝ) {r : ℝ} (hr : 0 < r) :
    ellipticUmbilicDiffraction x y z (r ^ 3) =
      (r : ℂ) * ellipticUmbilicIntegral (r ^ 2 * x) (r ^ 2 * y) (r * z) := by
  have h13 : (r ^ 3) ^ (1 / 3 : ℝ) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have h23 : (r ^ 3) ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  rw [ellipticUmbilicDiffraction_eq_scale x y z (pow_pos hr 3)]
  simp only [umbilicSingularityIndex, umbilicCoordinateIndex, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h13, h23]
  rw [mul_comm x, mul_comm y, mul_comm z]

/-- DLMF 36.2.11 (`U = E`): `k ∫∫ exp(ikΦ^{(E)}) ds dt` as an iterated improper integral
converges to `Ψ^{(E)}(x; k)` for `k > 0`. -/
@[dlmf 36.2.E11]
theorem hasIteratedIntegral_ellipticUmbilicDiffraction (x y z : ℝ) {k : ℝ} (hk : 0 < k) :
    ∃ g : ℝ → ℂ, (∀ t : ℝ, HasIntegralWholeLine
        (fun s : ℝ => (k : ℂ) * exp (I * k * ellipticUmbilicPotential s t x y z)) (g t)) ∧
      HasIntegralWholeLine g (ellipticUmbilicDiffraction x y z k) := by
  let r : ℝ := k ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hk _
  have hr3 : r ^ 3 = k := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
    norm_num
  have hr3C : (r : ℂ) ^ 3 = (k : ℂ) := by exact_mod_cast hr3
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hiC : (k : ℂ) * ((r⁻¹ : ℝ) : ℂ) = (r : ℂ) ^ 2 := by
    rw [← hr3C, ofReal_inv]
    field_simp
  obtain ⟨g, hg, houter⟩ := hasIteratedIntegral_ellipticUmbilicIntegral
    (r ^ 2 * x) (r ^ 2 * y) (r * z)
  refine ⟨fun t => (r : ℂ) ^ 2 * g (r * t), fun t => ?_, ?_⟩
  · have h := hasIntegralWholeLine_const_mul (k : ℂ) (hasIntegralWholeLine_comp_pos_mul hr
      (hg (r * t)))
    have hpt (s : ℝ) :
        ellipticUmbilicPotential ((r * s : ℝ) : ℂ) ((r * t : ℝ) : ℂ)
          (r ^ 2 * x) (r ^ 2 * y) (r * z) =
            (k : ℂ) * ellipticUmbilicPotential s t x y z := by
      rw [ofReal_mul, ofReal_mul, ellipticUmbilicPotential_scale, hr3C]
    simp_rw [hpt, ← mul_assoc (I : ℂ), ← mul_assoc (k : ℂ), hiC] at h
    exact h
  · have h := hasIntegralWholeLine_const_mul ((r : ℂ) ^ 2)
      (hasIntegralWholeLine_comp_pos_mul hr houter)
    have hf : (r : ℂ) ^ 2 * ((r⁻¹ : ℝ) : ℂ) = (r : ℂ) := by
      rw [ofReal_inv]
      field_simp
    rw [← mul_assoc, hf, ← ellipticUmbilicDiffraction_eq_scaled x y z hr, hr3] at h
    exact h

/-! ### One-dimensional representations of the umbilic integrals (§36.2(i)) -/

/-- DLMF 36.2.6: `Ψ^{(E)}(x) = 2√(π/3) exp(i(4z³/27 + xz/3 - π/4)) ∫ exp(i(u⁶ + 2zu⁴ + (z² + x)u²
+ y²/(12u²))) du`, the contour running from `∞e^{-7πi/12}` to `∞e^{πi/12}` and passing to the lower
right of `u = 0` (rays from radius one and the arc of the unit circle from `-7π/12` to `π/12`). -/
@[dlmf 36.2.E6]
theorem ellipticUmbilicIntegral_eq_contour (x y z : ℝ) :
    ellipticUmbilicIntegral x y z = 2 * (Real.sqrt (π / 3) : ℂ) *
      exp (I * (4 / 27 * (z : ℂ) ^ 3 + 1 / 3 * x * z - π / 4)) *
      DLMF.Airy.contourIntegral (fun u => exp (I * (u ^ 6 + 2 * z * u ^ 4 +
        ((z : ℂ) ^ 2 + x) * u ^ 2
        + (y : ℂ) ^ 2 / (12 * u ^ 2)))) (-7 * π / 12) (π / 12) := by
  sorry

/-- DLMF 36.2.7:
`Ψ^{(E)}(x) = (4π/3^{1/3}) exp(i(2z³/27 - xz/3)) (e^{-iπ/6} F₊(x) + e^{iπ/6} F₋(x))`
with
`F_±(x) = ∫₀^∞ cos(r y e^{±iπ/6}) exp(2ir²z e^{±iπ/3}) Ai(3^{2/3}r² + 3^{-1/3}e^{∓iπ/3}(z²/3 - x))
dr`; here `F σ` with `σ = 1` is `F₊` and `σ = -1` is `F₋`. -/
@[dlmf 36.2.E7]
theorem ellipticUmbilicIntegral_eq_airy (x y z : ℝ) :
    let F : ℂ → ℂ := fun σ => ∫ r in Ioi (0 : ℝ),
      Complex.cos (r * y * exp (σ * I * π / 6)) * exp (2 * I * r ^ 2 * z * exp (σ * I * π / 3)) *
        DLMF.Airy.airyAi ((((3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * r ^ 2 +
          (((3 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) * exp (-σ * I * π / 3) * ((z : ℂ) ^ 2 / 3 - x))
    ellipticUmbilicIntegral x y z = 4 * π / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
      exp (I * (2 / 27 * (z : ℂ) ^ 3 - 1 / 3 * x * z)) *
      (exp (-I * π / 6) * F 1 + exp (I * π / 6) * F (-1)) := by
  sorry

/-- Integrating out the inner variable of `Ψ^{(H)}` with the fold-Airy formula:
`Ψ^{(H)}(x) = (2π/3^{1/3}) ∫ d(r) exp(i(t³ + xt)) Ai((zt + y)/3^{1/3}) dr`, `t = t(r)` on the
cubic V-contour, the integrand being integrable. -/
private lemma hyperbolicUmbilicIntegral_eq_fold_airy (x y z : ℝ) :
    Integrable (fun r : ℝ => cuspoidContourDir 1 r *
      (exp (I * (cuspoidContour 1 r ^ 3 + x * cuspoidContour 1 r)) *
        DLMF.Airy.airyAi ((z * cuspoidContour 1 r + y) / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)))) ∧
      hyperbolicUmbilicIntegral x y z = 2 * π / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        ∫ r : ℝ, cuspoidContourDir 1 r *
          (exp (I * (cuspoidContour 1 r ^ 3 + x * cuspoidContour 1 r)) *
            DLMF.Airy.airyAi ((z * cuspoidContour 1 r + y) /
              (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ))) := by
  set a : ℂ := (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) with ha
  set h0 : ℂ → ℂ := fun s => exp (I * (s ^ 3 + x * s)) * DLMF.Airy.airyAi ((z * s + y) / a)
    with hh0
  set f : ℝ → ℂ := fun r => cuspoidContourDir 1 r * h0 (cuspoidContour 1 r) with hf
  have hint := HyperbolicUmbilic.integrable_hyperbolicUmbilicContourIntegrand x y z
  have hinner : ∀ r : ℝ, ∫ q : ℝ, cuspoidContourDir 1 r * cuspoidContourDir 1 q *
      exp (I * hyperbolicUmbilicPotential (cuspoidContour 1 r) (cuspoidContour 1 q) x y z) =
      2 * π / a * f r := by
    intro r
    have e : ∀ q : ℝ, cuspoidContourDir 1 r * cuspoidContourDir 1 q *
        exp (I * hyperbolicUmbilicPotential (cuspoidContour 1 r) (cuspoidContour 1 q) x y z) =
        (cuspoidContourDir 1 r * exp (I * (cuspoidContour 1 r ^ 3 + x * cuspoidContour 1 r))) *
          (cuspoidContourDir 1 q * exp (I * (cuspoidContour 1 q ^ 3 +
            (z * cuspoidContour 1 r + y) * cuspoidContour 1 q))) := by
      intro q
      rw [mul_mul_mul_comm, ← exp_add]
      congr 2
      unfold hyperbolicUmbilicPotential; ring
    simp_rw [e]
    rw [integral_const_mul, HyperbolicUmbilic.integral_foldContourIntegrand_eq_airyAi, hf, hh0]
    simp only
    ring
  have hval : hyperbolicUmbilicIntegral x y z = 2 * π / a * ∫ r, f r := by
    unfold hyperbolicUmbilicIntegral
    rw [Measure.volume_eq_prod] at hint ⊢
    rw [integral_prod _ hint]
    simp_rw [hinner]
    rw [integral_const_mul]
  have hfint : Integrable f := by
    rw [Measure.volume_eq_prod] at hint
    have h2 : Integrable (fun r : ℝ => 2 * π / a * f r) := by
      have := (hint.integral_prod_left)
      simp only at this
      refine this.congr (ae_of_all _ fun r => ?_)
      exact hinner r
    have ha0 : (2 * π / a : ℂ) ≠ 0 := by
      have : (a : ℂ) ≠ 0 := by rw [ha]; exact ofReal_ne_zero.mpr (by positivity)
      have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      exact div_ne_zero (mul_ne_zero two_ne_zero hpi) this
    have := h2.const_mul (2 * π / a)⁻¹
    refine this.congr (ae_of_all _ fun r => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  exact ⟨hfint, hval⟩

/-- DLMF 36.2.5 for `U = H` as an iterated improper integral: for each real `t` the inner
`s`-integral converges, and the outer `t`-integral of the result converges to `Ψ^{(H)}(x)`. -/
@[dlmf 36.2.E5]
theorem hasIteratedIntegral_hyperbolicUmbilicIntegral (x y z : ℝ) :
    ∃ g : ℝ → ℂ, (∀ t : ℝ, HasIntegralWholeLine
        (fun s : ℝ => exp (I * hyperbolicUmbilicPotential s t x y z)) (g t)) ∧
      HasIntegralWholeLine g (hyperbolicUmbilicIntegral x y z) := by
  let a : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ)
  let f : ℂ → ℂ := fun w => exp (I * (w ^ 3 + (y : ℂ) * w)) *
    DLMF.Airy.airyAi (((x : ℂ) + (z : ℂ) * w) / (a : ℂ))
  let c : ℂ := 2 * π / (a : ℂ)
  obtain ⟨hf, hval⟩ := hyperbolicUmbilicIntegral_eq_fold_airy y x z
  have ha (w : ℂ) : ((z : ℂ) * w + (x : ℂ)) / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) =
      ((x / a : ℝ) : ℂ) + ((z / a : ℝ) : ℂ) * w := by
    dsimp only [a]
    push_cast
    ring
  have hfa (w : ℂ) : f w = exp (I * (w ^ 3 + (y : ℂ) * w)) *
      DLMF.Airy.airyAi (((x / a : ℝ) : ℂ) + ((z / a : ℝ) : ℂ) * w) := by
    dsimp only [f]
    rw [add_comm (x : ℂ) ((z : ℂ) * w), ha]
  simp_rw [ha] at hf hval
  have houter := hasIntegralWholeLine_cubicAiry y (x / a) (z / a) hf
  simp_rw [← hfa] at houter hval
  refine ⟨fun t => c * f t, fun t => ?_, ?_⟩
  · have ht := hasIntegralWholeLine_const_mul (exp (I * ((t : ℂ) ^ 3 + y * t)))
      (hasIntegralWholeLine_cuspoidIntegral 1 ![z * t + x])
    have heq (s : ℝ) : exp (I * ((t : ℂ) ^ 3 + y * t)) *
        exp (I * cuspoidPotential 1 (s : ℂ) ![z * t + x]) =
          exp (I * hyperbolicUmbilicPotential s t x y z) := by
      rw [← exp_add]
      congr 1
      simp only [cuspoidPotential, hyperbolicUmbilicPotential, Fin.sum_univ_one,
        Matrix.cons_val_zero, Fin.val_zero, Nat.zero_add, pow_one]
      push_cast
      ring
    have hv : exp (I * ((t : ℂ) ^ 3 + y * t)) * cuspoidIntegral 1 ![z * t + x] = c * f t := by
      rw [cuspoidIntegral_one]
      have harg : (((z * t + x) / a : ℝ) : ℂ) =
          ((x : ℂ) + (z : ℂ) * (t : ℂ)) / (a : ℂ) := by push_cast; ring
      rw [harg]
      dsimp only [f, c, a]
      ring
    simp_rw [heq, hv] at ht
    exact ht
  · rw [hyperbolicUmbilicIntegral_swap x y, hval]
    exact hasIntegralWholeLine_const_mul c houter

/-- A positive dilation preserves the direction of both rays of the cubic contour. -/
private lemma cuspoidContourDir_one_pos_mul {r : ℝ} (hr : 0 < r) (t : ℝ) :
    cuspoidContourDir 1 (r * t) = cuspoidContourDir 1 t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [cuspoidContourDir_of_nonneg 1 (mul_nonneg hr.le ht), cuspoidContourDir_of_nonneg 1 ht]
  · rw [cuspoidContourDir_of_neg (mul_neg_of_pos_of_neg hr ht), cuspoidContourDir_of_neg ht]

/-- The cubic potential scales by the cube of a positive dilation when the linear and
quadratic coefficients are scaled by complementary powers. -/
private lemma hyperbolicUmbilicPotential_scale (r x y z : ℝ) (s t : ℂ) :
    hyperbolicUmbilicPotential ((r : ℂ) * s) ((r : ℂ) * t) (r ^ 2 * x) (r ^ 2 * y) (r * z) =
      (r : ℂ) ^ 3 * hyperbolicUmbilicPotential s t x y z := by
  simp only [hyperbolicUmbilicPotential]
  push_cast
  ring

/-- The canonical product contour scales with the cubic root of the frequency. -/
private lemma hyperbolicUmbilicDiffraction_eq_scaled (x y z : ℝ) {r : ℝ} (hr : 0 < r) :
    hyperbolicUmbilicDiffraction x y z (r ^ 3) =
      (r : ℂ) * hyperbolicUmbilicIntegral (r ^ 2 * x) (r ^ 2 * y) (r * z) := by
  let F : ℝ × ℝ → ℂ := fun p => cuspoidContourDir 1 p.1 * cuspoidContourDir 1 p.2 *
    exp (I * hyperbolicUmbilicPotential (cuspoidContour 1 p.1) (cuspoidContour 1 p.2)
      (r ^ 2 * x) (r ^ 2 * y) (r * z))
  have hcontour (t : ℝ) : cuspoidContour 1 (r * t) = (r : ℂ) * cuspoidContour 1 t := by
    rw [cuspoidContour, cuspoidContourDir_one_pos_mul hr, ofReal_mul, mul_assoc]
    rfl
  have hp (p : ℝ × ℝ) : F (r • p) =
      cuspoidContourDir 1 p.1 * cuspoidContourDir 1 p.2 *
        exp (I * ((r ^ 3 : ℝ) : ℂ) *
          hyperbolicUmbilicPotential (cuspoidContour 1 p.1) (cuspoidContour 1 p.2) x y z) := by
    dsimp only [F, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [cuspoidContourDir_one_pos_mul hr, cuspoidContourDir_one_pos_mul hr, hcontour, hcontour,
      hyperbolicUmbilicPotential_scale, ofReal_pow, ← mul_assoc I]
  have hfi : hyperbolicUmbilicIntegral (r ^ 2 * x) (r ^ 2 * y) (r * z) = ∫ p, F p := rfl
  rw [hyperbolicUmbilicDiffraction, hfi]
  simp_rw [← hp]
  rw [Measure.integral_comp_smul_of_nonneg volume F r (hR := hr.le),
    Module.finrank_prod, Module.finrank_self, Complex.real_smul, ofReal_inv,
    ofReal_pow, ofReal_pow]
  norm_num only [Nat.reduceAdd]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  field_simp

/-- DLMF 36.2.11 (`U = H`): `k ∫∫ exp(ikΦ^{(H)}) ds dt` as an iterated improper integral
converges to `Ψ^{(H)}(x; k)` for `k > 0`. -/
@[dlmf 36.2.E11]
theorem hasIteratedIntegral_hyperbolicUmbilicDiffraction (x y z : ℝ) {k : ℝ} (hk : 0 < k) :
    ∃ g : ℝ → ℂ, (∀ t : ℝ, HasIntegralWholeLine
        (fun s : ℝ => (k : ℂ) * exp (I * k * hyperbolicUmbilicPotential s t x y z)) (g t)) ∧
      HasIntegralWholeLine g (hyperbolicUmbilicDiffraction x y z k) := by
  let r : ℝ := k ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hk _
  have hr3 : r ^ 3 = k := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
    norm_num
  have hr3C : (r : ℂ) ^ 3 = (k : ℂ) := by exact_mod_cast hr3
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hiC : (k : ℂ) * ((r⁻¹ : ℝ) : ℂ) = (r : ℂ) ^ 2 := by
    rw [← hr3C, ofReal_inv]
    field_simp
  obtain ⟨g, hg, houter⟩ := hasIteratedIntegral_hyperbolicUmbilicIntegral
    (r ^ 2 * x) (r ^ 2 * y) (r * z)
  refine ⟨fun t => (r : ℂ) ^ 2 * g (r * t), fun t => ?_, ?_⟩
  · have h := hasIntegralWholeLine_const_mul (k : ℂ) (hasIntegralWholeLine_comp_pos_mul hr
      (hg (r * t)))
    have hpt (s : ℝ) :
        hyperbolicUmbilicPotential ((r * s : ℝ) : ℂ) ((r * t : ℝ) : ℂ)
          (r ^ 2 * x) (r ^ 2 * y) (r * z) =
            (k : ℂ) * hyperbolicUmbilicPotential s t x y z := by
      rw [ofReal_mul, ofReal_mul, hyperbolicUmbilicPotential_scale, hr3C]
    simp_rw [hpt, ← mul_assoc (I : ℂ), ← mul_assoc (k : ℂ), hiC] at h
    exact h
  · have h := hasIntegralWholeLine_const_mul ((r : ℂ) ^ 2)
      (hasIntegralWholeLine_comp_pos_mul hr houter)
    have hf : (r : ℂ) ^ 2 * ((r⁻¹ : ℝ) : ℂ) = (r : ℂ) := by
      rw [ofReal_inv]
      field_simp
    rw [← mul_assoc, hf, ← hyperbolicUmbilicDiffraction_eq_scaled x y z hr, hr3] at h
    exact h

/-- DLMF 36.2.9: `Ψ^{(H)}(x) = (2π/3^{1/3}) ∫ exp(i(s³ + xs)) Ai((zs + y)/3^{1/3}) ds`, the contour
running from `∞e^{5πi/6}` to `∞e^{πi/6}` (the integrand is entire). -/
@[dlmf 36.2.E9]
theorem hyperbolicUmbilicIntegral_eq_airy (x y z : ℝ) :
    hyperbolicUmbilicIntegral x y z = 2 * π / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
      DLMF.Airy.contourIntegral (fun s => exp (I * (s ^ 3 + x * s)) *
        DLMF.Airy.airyAi ((z * s + y) / (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)))
        (5 * π / 6) (π / 6) := by
  set a : ℂ := (((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)
  set h0 : ℂ → ℂ := fun s => exp (I * (s ^ 3 + x * s)) * DLMF.Airy.airyAi ((z * s + y) / a)
    with hh0
  set f : ℝ → ℂ := fun r => cuspoidContourDir 1 r * h0 (cuspoidContour 1 r) with hf
  obtain ⟨hfint, hval⟩ := hyperbolicUmbilicIntegral_eq_fold_airy x y z
  change Integrable f at hfint
  change hyperbolicUmbilicIntegral x y z = 2 * π / a * ∫ r, f r at hval
  have hθ : (cuspoidAngle 1 : ℂ) = ((π / 6 : ℝ) : ℂ) := by
    unfold cuspoidAngle; push_cast; ring
  have h56 : exp (((5 * π / 6 : ℝ) : ℂ) * I) = -exp (-(cuspoidAngle 1 : ℂ) * I) := by
    rw [show (5 * π / 6 : ℝ) = -(π / 6) + π by ring, DLMF.Airy.exp_add_pi_mul_I, hθ]
    push_cast; ring_nf
  have hR : ∫ r in Ioi (0 : ℝ), f r = DLMF.Airy.rayIntegral h0 (π / 6) 0 := by
    rw [DLMF.Airy.rayIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    simp only [hf, cuspoidContour, cuspoidContourDir_of_nonneg 1 hr.le, hθ]
  have hneg : ∀ r : ℝ, 0 < r → f (-r) =
      -(exp (((5 * π / 6 : ℝ) : ℂ) * I) * h0 ((r : ℂ) * exp (((5 * π / 6 : ℝ) : ℂ) * I))) := by
    intro r hr
    simp only [hf, cuspoidContour, cuspoidContourDir_of_odd_of_neg (by decide : ¬ Even 1)
      (by linarith : -r < 0), h56]
    push_cast
    ring_nf
  have hL : ∫ r in Iic (0 : ℝ), f r = -DLMF.Airy.rayIntegral h0 (5 * π / 6) 0 := by
    have := integral_comp_neg_Ioi 0 f
    rw [neg_zero] at this
    rw [← this, DLMF.Airy.rayIntegral, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => hneg r hr
  have hray1 : IntegrableOn (fun t : ℝ => exp (((π / 6 : ℝ) : ℂ) * I) *
      h0 ((t : ℂ) * exp (((π / 6 : ℝ) : ℂ) * I))) (Ioi 0) := by
    refine hfint.integrableOn.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    simp only [hf, cuspoidContour, cuspoidContourDir_of_nonneg 1 hr.le, hθ]
  have hray2 : IntegrableOn (fun t : ℝ => exp (((5 * π / 6 : ℝ) : ℂ) * I) *
      h0 ((t : ℂ) * exp (((5 * π / 6 : ℝ) : ℂ) * I))) (Ioi 0) := by
    have := (hfint.comp_neg.integrableOn (s := Ioi 0)).neg
    refine this.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    rw [Pi.neg_apply, hneg r hr, neg_neg]
  obtain ⟨G, hG⟩ := exists_hasDerivAt_primitive (f := h0) (by
    rw [hh0]
    exact (by fun_prop : Differentiable ℂ fun s : ℂ => exp (I * (s ^ 3 + x * s))).mul
      (DLMF.Airy.differentiable_airyAi.comp (by fun_prop)))
  have hc : Continuous h0 := by
    rw [hh0]
    exact (by fun_prop : Continuous fun s : ℂ => exp (I * (s ^ 3 + x * s))).mul
      (DLMF.Airy.differentiable_airyAi.continuous.comp (by fun_prop))
  rw [DLMF.Airy.IntegralRepresentation.contourIntegral_eq_rays hG hc (5 * π / 6) (π / 6)
      hray2 hray1, hval,
    ← intervalIntegral.integral_Iic_add_Ioi hfint.integrableOn hfint.integrableOn (b := 0),
    hL, hR]

end DLMF.CoalescingSaddles

end
