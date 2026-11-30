/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.GeneralizedContours.ReidIntegrals
public import DLMF.Airy.Framework
import DLMF.Airy.Scorer.Expansions
import DLMF.Airy.Scorer.Representations
import DLMF.Airy.Bessel
import Mathlib.Analysis.Complex.HasPrimitives
import DLMF.Airy.Basic.Properties

/-!
# Integral representations of Airy functions: contours and oscillatory integrals (DLMF §9.5)

The contour integrals for `Ai` and `Bi` and the real oscillatory integrals 9.5.1–9.5.3,
together with the Scorer integral for `Gi`. The Gaussian, cubic and Laplace-type integrals are
in `DLMF.Airy.IntegralRepresentations`.

## Main definitions

* `IntegralRepresentation.kernel`, `IntegralRepresentation.oscillatory`: the Airy integrand and its
  oscillatory form for real `x`.
* `IntegralRepresentation.w`: an auxiliary ray integral.

## Main results

* `airyAi_cos_integral`: `Ai(x) = π⁻¹ ∫₀^∞ cos(t³/3 + xt) dt` (DLMF 9.5.1).
* `airyAi_neg_cos_integral`: DLMF 9.5.2.
* `airyBi_real_integral`: DLMF 9.5.3.
* `airyAi_contour_integral`, `airyBi_contour_integral`: DLMF 9.5.4, 9.5.5.
* `scorerGi_sin_integral`: `Gi(x) = π⁻¹ ∫₀^∞ sin(t³/3 + xt) dt` (DLMF 9.12.19).
* `contourIntegral_airy_eq_reidContour`: Airy contours are Reid contours with `p = 0`
  rotated by `π`.

## Implementation notes

The oscillatory integrals are improper integrals, stated as limits of integrals over `[0, R]`.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics
open scoped Real Topology
open DLMF.Core

namespace DLMF.Airy

/-- `e^{(θ+π)i} = -e^{θi}`. -/
theorem exp_add_pi_mul_I (θ : ℝ) : exp (((θ + π : ℝ) : ℂ) * I) = -exp (θ * I) := by
  push_cast; rw [add_mul, exp_add, exp_pi_mul_I]; ring

/-- The Airy contour integrand at `u` equals the Reid kernel (p = 0) at `-u`. -/
theorem reidKernel_zero_eq_airyIntegrand (z w : ℂ) {u : ℂ} (hu : exp w = -u) :
    reidKernel z 0 w = exp (u ^ 3 / 3 - z * u) := by
  rw [reidKernel, show exp (3 * w) = exp w ^ 3 by rw [← exp_nat_mul]; push_cast; ring_nf, hu]
  congr 1; ring

/-- Airy rays are Reid rays (p = 0) rotated by `π`. -/
theorem rayIntegral_airy_eq_reidRay (z : ℂ) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    rayIntegral (fun t => exp (t ^ 3 / 3 - z * t)) θ r = -reidRay z 0 (θ + π) r := by
  rw [rayIntegral, reidRay, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) => ?_
  have ht0 : 0 < t := hr.trans_lt ht
  rw [reidKernel_zero_eq_airyIntegrand z _ (u := t * exp (θ * I)), exp_add_pi_mul_I]
  · ring
  · rw [exp_add, exp_log (ofReal_ne_zero.mpr ht0.ne'), exp_add_pi_mul_I]; ring

/-- Airy arcs are Reid arcs (p = 0) rotated by `π`. -/
theorem arcIntegral_airy_eq_reidArc (z : ℂ) (α β : ℝ) :
    arcIntegral (fun t => exp (t ^ 3 / 3 - z * t)) α β = -reidArc z 0 (α + π) (β + π) := by
  rw [arcIntegral, reidArc, ← intervalIntegral.integral_comp_add_right,
      ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [reidKernel_zero_eq_airyIntegrand z _ (u := exp (θ * I)), exp_add_pi_mul_I]
  · ring
  · exact exp_add_pi_mul_I θ

/-- Airy contours are Reid contours (p = 0) rotated by `π`. -/
theorem contourIntegral_airy_eq_reidContour (z : ℂ) (α β : ℝ) :
    contourIntegral (fun t => exp (t ^ 3 / 3 - z * t)) α β =
      -reidContour z 0 (α + π) (β + π) := by
  rw [contourIntegral, reidContour, rayIntegral_airy_eq_reidRay z α zero_le_one,
    rayIntegral_airy_eq_reidRay z β zero_le_one, arcIntegral_airy_eq_reidArc]
  ring

/-- Reversing the orientation of a contour. -/
theorem contourIntegral_swap (f : ℂ → ℂ) (α β : ℝ) :
    contourIntegral f α β = -contourIntegral f β α := by
  rw [contourIntegral, contourIntegral, arcIntegral, arcIntegral, intervalIntegral.integral_symm]
  ring

/-- Concatenation of Reid contours. -/
theorem reidContour_add_adjacent (z p : ℂ) (a b c : ℝ) :
    reidContour z p a b + reidContour z p b c = reidContour z p a c := by
  rw [reidContour, reidContour, reidContour, ← reidArc_add_adjacent z p a b c]
  ring

/-- `Ai(z) = (2πi)⁻¹ ∫ exp(t³/3 - zt) dt` along a contour from `∞ e^{-πi/3}` to
`∞ e^{πi/3}` (DLMF 9.5.4). -/
@[dlmf 9.5.E4]
theorem airyAi_contour_integral (z : ℂ) :
    airyAi z = contourIntegral (fun t => exp (t ^ 3 / 3 - z * t)) (-π / 3) (π / 3) /
        (2 * π * I) := by
  rw [contourIntegral_swap, contourIntegral_airy_eq_reidContour, ← reidAiryA_zero_parameter,
    show π / 3 + π = 4 * π / 3 by ring, show -π / 3 + π = 2 * π / 3 by ring]
  simp only [reidAiryA, Fin.val_zero]
  ring

/-- `Bi(z) = (2π)⁻¹ (∫_{-∞}^{∞e^{πi/3}} + ∫_{-∞}^{∞e^{-πi/3}}) exp(t³/3 - zt) dt`
(DLMF 9.5.5). -/
@[dlmf 9.5.E5]
theorem airyBi_contour_integral (z : ℂ) :
    airyBi z = (contourIntegral (fun t => exp (t ^ 3 / 3 - z * t)) π (π / 3) +
      contourIntegral (fun t => exp (t ^ 3 / 3 - z * t)) π (-π / 3)) / (2 * π) := by
  rw [contourIntegral_airy_eq_reidContour, contourIntegral_airy_eq_reidContour,
    show π + π = 2 * π by ring, show π / 3 + π = 4 * π / 3 by ring,
    show -π / 3 + π = 2 * π / 3 by ring,
                                     ← reidContour_add_adjacent z 0 (2 * π) (4 * π / 3) (2 * π / 3)]
  have h0 : reidContour z 0 (4 * π / 3) (2 * π / 3) = 2 * π * I * airyAi z := by
    rw [← reidAiryA_zero_parameter]; simp only [reidAiryA, Fin.val_zero]
    field_simp
  have h1 : reidContour z 0 (2 * π) (4 * π / 3) =
      2 * π * I * (exp (2 * π * I / 3) * airyAi (z * exp (2 * π * I / 3))) := by
    rw [← (reidAiryA_zero_rotations z).1]; simp only [reidAiryA, Fin.val_one]
    field_simp
  rw [h0, h1, airyBi_eq_airyAi_omega]
  have hs := airyAi_add_omega z
  set b := airyAi (z * exp (2 * π * I / 3))
  set c := airyAi (z * exp (-(2 * π * I / 3)))
  rw [exp_two_pi_I_div_three, exp_neg_two_pi_I_div_three] at hs
  rw [exp_two_pi_I_div_three, exp_pi_I_div_six, exp_neg_pi_I_div_six]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination 2 * I * hs + 2 *
      (((Real.sqrt 3 / 2 : ℝ) : ℂ) * c + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * b) * I_sq

/-! ### The oscillatory integrals 9.5.1–9.5.3

The contours of 9.5.4–9.5.5 are collapsed onto rays from the origin (the integrand is entire),
and `∫₀^R e^{i(t³/3+xt)} dt` is rotated onto the ray `arg t = π/6`; the arc of radius `R`
vanishes by a Jordan-type bound. Real and imaginary parts give 9.5.1 and 9.5.3; 9.5.2 is a
linear substitution in 9.5.1.
-/

/-- Derivative of a primitive along the line `r ↦ r c`. -/
theorem IntegralRepresentation.hasDerivAt_ray {f g : ℂ → ℂ} (hg : ∀ w, HasDerivAt g (f w) w)
    (c : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => g (r * c)) (c * f (r * c)) r := by
  have h := (hg ((r : ℂ) * c)).comp (r : ℂ) ((hasDerivAt_id (r : ℂ)).mul_const c)
  simp only [Function.comp_def, id, one_mul] at h
  rw [mul_comm]
  exact h.comp_ofReal

/-- Derivative of a primitive along the circle `y ↦ R e^{iy}`. -/
theorem IntegralRepresentation.hasDerivAt_arc {f g : ℂ → ℂ}
    (hg : ∀ w, HasDerivAt g (f w) w) (R y : ℝ) :
    HasDerivAt (fun y : ℝ => g (R * exp (y * I)))
        (I * R * exp (y * I) * f (R * exp (y * I))) y := by
  have h1 : HasDerivAt (fun w : ℂ => (R : ℂ) * exp (w * I)) (R * (exp (y * I) * I)) (y : ℂ) :=
    ((hasDerivAt_id (y : ℂ)).mul_const I).cexp.const_mul (R : ℂ) |>.congr_deriv (by simp)
  have h2 : HasDerivAt (fun w : ℂ => g (R * exp (w * I)))
      (f (R * exp (y * I)) * (R * (exp (y * I) * I))) (y : ℂ) := (hg _).comp (y : ℂ) h1
  have h := h2.comp_ofReal
  rw [show I * R * exp (y * I) * f (R * exp (y * I)) =
    f (R * exp (y * I)) * (R * (exp (y * I) * I)) by ring]
  exact h

/-- Integral of an entire function along a segment of the line `r ↦ r c`, via a primitive. -/
theorem IntegralRepresentation.integral_segment {f g : ℂ → ℂ} (hg : ∀ w, HasDerivAt g (f w) w)
    (hf : Continuous f) (c : ℂ) (a b : ℝ) :
    ∫ r in a..b, c * f (r * c) = g (b * c) - g (a * c) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => IntegralRepresentation.hasDerivAt_ray hg c r)
    ((continuous_const.mul
        (hf.comp (continuous_ofReal.mul continuous_const))).intervalIntegrable _ _)

/-- Integral of an entire function along an arc of the circle of radius `R`, via a primitive. -/
theorem IntegralRepresentation.integral_arc {f g : ℂ → ℂ} (hg : ∀ w, HasDerivAt g (f w) w)
    (hf : Continuous f) (R α β : ℝ) :
    ∫ y in α..β, I * R * exp (y * I) * f (R * exp (y * I)) =
      g (R * exp (β * I)) - g (R * exp (α * I)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => IntegralRepresentation.hasDerivAt_arc hg R y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)



/-- A ray integral from the origin splits into the segment `[0, e^{iθ}]` and the ray from radius
one. -/
theorem IntegralRepresentation.rayIntegral_zero {f g : ℂ → ℂ} (hg : ∀ w, HasDerivAt g (f w) w)
    (hf : Continuous f) (θ : ℝ)
    (hint : IntegrableOn (fun t : ℝ => exp (θ * I) * f (t * exp (θ * I))) (Ioi 0)) :
    rayIntegral f θ 0 = (g (exp (θ * I)) - g 0) + rayIntegral f θ 1 := by
  rw [rayIntegral, rayIntegral, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
    ← intervalIntegral.integral_of_le zero_le_one, IntegralRepresentation.integral_segment hg hf]
  simp

/-- For an entire integrand, a contour integral is the difference of two ray integrals from the
origin. -/
theorem IntegralRepresentation.contourIntegral_eq_rays {f g : ℂ → ℂ}
    (hg : ∀ w, HasDerivAt g (f w) w)
    (hf : Continuous f) (α β : ℝ)
    (hα : IntegrableOn (fun t : ℝ => exp (α * I) * f (t * exp (α * I))) (Ioi 0))
    (hβ : IntegrableOn (fun t : ℝ => exp (β * I) * f (t * exp (β * I))) (Ioi 0)) :
    contourIntegral f α β = -rayIntegral f α 0 + rayIntegral f β 0 := by
  rw [IntegralRepresentation.rayIntegral_zero hg hf α hα,
      IntegralRepresentation.rayIntegral_zero hg hf β hβ, contourIntegral,
    arcIntegral]
  have h := IntegralRepresentation.integral_arc hg hf 1 α β
  simp only [ofReal_one, one_mul, mul_one] at h
  rw [h]
  ring

/-- The Airy integrand `exp(t³/3 - zt)` is integrable along a ray with `e^{3iθ} = -1`. -/
theorem IntegralRepresentation.integrableOn_ray (z : ℂ) {θ : ℝ} (hθ : exp (3 * (θ * I)) = -1) :
    IntegrableOn (fun t : ℝ => exp (θ * I) *
      exp (((t : ℂ) * exp (θ * I)) ^ 3 / 3 - z * ((t : ℂ) * exp (θ * I)))) (Ioi 0) := by
  have hb : (0 : ℝ) < 1 / 3 := by norm_num
  refine (ScorerExpansions.integrableOn_pow_exp 0 (-‖z‖) hb).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h3 : ((t : ℂ) * exp (θ * I)) ^ 3 = -((t : ℂ) ^ 3) := by
      rw [mul_pow, ← exp_nat_mul]; push_cast; rw [hθ]; ring
    rw [h3, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_exp, pow_zero, one_mul]
    apply Real.exp_le_exp.mpr
    have hre : (-((t : ℂ) ^ 3) / 3 - z * ((t : ℂ) * exp (θ * I))).re =
        -(t ^ 3 / 3) - (z * exp (θ * I)).re * t := by
      have : z * ((t : ℂ) * exp (θ * I)) = (z * exp (θ * I)) * (t : ℂ) := by ring
      rw [this, sub_re, re_mul_ofReal]
      simp [pow_succ]
      ring
    rw [hre]
    have h1 : -(z * exp (θ * I)).re ≤ ‖z‖ := by
      refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ?_)
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
    nlinarith


/-- The Airy integrand `exp(t³/3 - x t)` for real `x`. -/
@[expose]
noncomputable def IntegralRepresentation.kernel (x : ℝ) (t : ℂ) : ℂ := exp (t ^ 3 / 3 - (x : ℂ) * t)

/-- The defining equation of `kernel`. -/
theorem IntegralRepresentation.kernel_def (x : ℝ) (t : ℂ) :
    IntegralRepresentation.kernel x t = exp (t ^ 3 / 3 - (x : ℂ) * t) := rfl

/-- The Airy integrand has an entire primitive. -/
theorem IntegralRepresentation.kernel_primitive (x : ℝ) :
    ∃ g : ℂ → ℂ, ∀ w, HasDerivAt g (IntegralRepresentation.kernel x w) w := by
  have hd : Differentiable ℂ (IntegralRepresentation.kernel x) := by
      unfold IntegralRepresentation.kernel; fun_prop
  obtain ⟨g, hg⟩ := hd.isExactOn_univ
  exact ⟨g, fun w => hg w (mem_univ w)⟩

/-- The Airy integrand is continuous. -/
theorem IntegralRepresentation.continuous_kernel (x : ℝ) : Continuous
    (IntegralRepresentation.kernel x) := by
  unfold IntegralRepresentation.kernel; fun_prop

/-- Complex conjugation reflects the Airy ray integrals for real `x`. -/
theorem IntegralRepresentation.conj_rayIntegral (x θ : ℝ) (r : ℝ) :
    (starRingEnd ℂ) (rayIntegral (IntegralRepresentation.kernel x) θ r) =
        rayIntegral (IntegralRepresentation.kernel x) (-θ) r := by
  rw [rayIntegral, rayIntegral, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have he : (starRingEnd ℂ) (exp (θ * I)) = exp (((-θ : ℝ) : ℂ) * I) := by
    rw [← exp_conj]; congr 1; simp
  simp only [IntegralRepresentation.kernel, map_mul, he, ← exp_conj, map_sub, map_div₀,
      map_pow, conj_ofReal,
    map_ofNat]

/-- `e^{3iθ} = -1` at the odd multiples of `π/3`. -/
theorem IntegralRepresentation.exp_three_mul (θ : ℝ) (k : ℤ) (h : θ = (2 * k + 1) * π / 3) :
    exp (3 * (θ * I)) = -1 := by
  rw [h, show (3 : ℂ) * ((((2 * k + 1) * π / 3 : ℝ)) * I) = (k : ℂ) * (2 * π * I) + π * I by
    push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, one_mul, exp_pi_mul_I]

/-- Integrability of the Airy integrand along the rays at odd multiples of `π/3`. -/
theorem IntegralRepresentation.integral_ray (x θ : ℝ) (k : ℤ) (h : θ = (2 * k + 1) * π / 3) :
    IntegrableOn (fun t : ℝ => exp (θ * I) *
        IntegralRepresentation.kernel x (t * exp (θ * I))) (Ioi 0) :=
  IntegralRepresentation.integrableOn_ray (x : ℂ) (IntegralRepresentation.exp_three_mul θ k h)

/-- The ray integral `w(x) = ∫₀^∞ e^{-iπ/3} exp(-t³/3 - x t e^{-iπ/3}) dt`. -/
@[expose]
noncomputable def IntegralRepresentation.w (x : ℝ) : ℂ :=
    rayIntegral (IntegralRepresentation.kernel x) (-π / 3) 0

/-- The defining equation of `w`. -/
theorem IntegralRepresentation.w_def (x : ℝ) :
    IntegralRepresentation.w x = rayIntegral (IntegralRepresentation.kernel x) (-π / 3) 0 := rfl

/-- The Airy contour integrals as differences of ray integrals from the origin. -/
theorem IntegralRepresentation.contour (x α β : ℝ) (kα kβ : ℤ) (hα : α = (2 * kα + 1) * π / 3)
    (hβ : β = (2 * kβ + 1) * π / 3) :
    contourIntegral (IntegralRepresentation.kernel x) α β =
      -rayIntegral (IntegralRepresentation.kernel x) α 0 +
          rayIntegral (IntegralRepresentation.kernel x) β 0 := by
  obtain ⟨g, hg⟩ := IntegralRepresentation.kernel_primitive x
  exact IntegralRepresentation.contourIntegral_eq_rays hg
      (IntegralRepresentation.continuous_kernel x) α β
    (IntegralRepresentation.integral_ray x α kα hα) (IntegralRepresentation.integral_ray x β kβ hβ)

/-- `π Ai(x) = -Im w(x)` for real `x`, from 9.5.4. -/
theorem IntegralRepresentation.pi_airyAi (x : ℝ) : (π : ℂ) * airyAi x =
    ((-(IntegralRepresentation.w x).im : ℝ) : ℂ) := by
  have h := airyAi_contour_integral (x : ℂ)
  have hc := IntegralRepresentation.contour x (-π / 3) (π / 3) (-1) 0 (by push_cast; ring)
      (by push_cast; ring)
  have hk : (fun t => exp (t ^ 3 / 3 - (x : ℂ) * t)) = IntegralRepresentation.kernel x := rfl
  rw [hk, hc] at h
  have hconj := IntegralRepresentation.conj_rayIntegral x (-π / 3) 0
  rw [show -(-π / 3) = π / 3 by ring] at hconj
  rw [← hconj] at h
  rw [h]
  change (π : ℂ) * ((-IntegralRepresentation.w x + (starRingEnd ℂ) (IntegralRepresentation.w x)) /
      (2 * π * I)) = _
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : -IntegralRepresentation.w x + (starRingEnd ℂ) (IntegralRepresentation.w x) = -2 * I *
      ((IntegralRepresentation.w x).im : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [hw]
  field_simp
  push_cast
  ring

/-- The Airy ray integral along the negative axis. -/
theorem IntegralRepresentation.ray_pi (x : ℝ) :
    rayIntegral (IntegralRepresentation.kernel x) π 0 = -∫ t : ℝ in Ioi 0,
        exp (-(t : ℂ) ^ 3 / 3 + x * t) := by
  rw [rayIntegral, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [IntegralRepresentation.kernel, exp_pi_mul_I]
  ring_nf

/-- `π Bi(x) - ∫₀^∞ e^{-t³/3+xt} dt = Re w(x)` for real `x`, from 9.5.5. -/
theorem IntegralRepresentation.pi_airyBi (x : ℝ) : (π : ℂ) * airyBi x -
    (∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 + x * t)) =
        (((IntegralRepresentation.w x).re : ℝ) : ℂ) := by
  have h := airyBi_contour_integral (x : ℂ)
  have hk : (fun t => exp (t ^ 3 / 3 - (x : ℂ) * t)) = IntegralRepresentation.kernel x := rfl
  rw [hk, IntegralRepresentation.contour x π (π / 3) 1 0 (by push_cast; ring) (by push_cast; ring),
    IntegralRepresentation.contour x π (-π / 3) 1 (-1) (by push_cast; ring) (by push_cast; ring),
    IntegralRepresentation.ray_pi] at h
  have hconj := IntegralRepresentation.conj_rayIntegral x (-π / 3) 0
  rw [show -(-π / 3) = π / 3 by ring] at hconj
  rw [← hconj] at h
  change airyBi x = (-(-_) + (starRingEnd ℂ) (IntegralRepresentation.w x) +
      (-(-_) + IntegralRepresentation.w x)) / (2 * π) at h
  rw [h]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : (starRingEnd ℂ) (IntegralRepresentation.w x) + IntegralRepresentation.w x = 2 *
      ((IntegralRepresentation.w x).re : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [neg_neg]
  calc (π : ℂ) * (((∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 + x * t)) +
         (starRingEnd ℂ) (IntegralRepresentation.w x) +
        ((∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 + x * t)) +
            IntegralRepresentation.w x)) / (2 * π)) -
        ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 + x * t) =
        ((starRingEnd ℂ) (IntegralRepresentation.w x) + IntegralRepresentation.w x) / 2 := by
            field_simp; ring
    _ = _ := by rw [hw]; ring


/-- The oscillatory integrand `exp(i(t³/3 + x t))`. -/
@[expose]
noncomputable def IntegralRepresentation.oscillatory (x : ℝ) (t : ℂ) : ℂ :=
    exp (I * (t ^ 3 / 3 + (x : ℂ) * t))

/-- The defining equation of `oscillatory`. -/
theorem IntegralRepresentation.oscillatory_def (x : ℝ) (t : ℂ) :
    IntegralRepresentation.oscillatory x t = exp (I * (t ^ 3 / 3 + (x : ℂ) * t)) := rfl

/-- The oscillatory integrand is continuous. -/
theorem IntegralRepresentation.continuous_oscillatory (x : ℝ) : Continuous
    (IntegralRepresentation.oscillatory x) := by
  unfold IntegralRepresentation.oscillatory; fun_prop

/-- `(e^{iπ/6})³ = i`. -/
theorem IntegralRepresentation.exp_sixth_cube : exp (((π / 6 : ℝ) : ℂ) * I) ^ 3 = I := by
  rw [← exp_nat_mul, show ((3 : ℕ) : ℂ) * (((π / 6 : ℝ) : ℂ) * I) = π / 2 * I by push_cast; ring,
    exp_pi_div_two_mul_I]

/-- `e^{-iπ/3} = -i e^{iπ/6}`. -/
theorem IntegralRepresentation.exp_neg_third : exp (((-π / 3 : ℝ) : ℂ) * I) = -I *
    exp (((π / 6 : ℝ) : ℂ) * I) := by
  rw [show (((-π / 3 : ℝ) : ℂ) * I) = ((π / 6 : ℝ) : ℂ) * I - π / 2 * I by push_cast; ring,
    exp_sub, exp_pi_div_two_mul_I, div_I]
  ring

/-- The rotated oscillatory integrand is `i` times the Airy ray integrand at angle `-π/3`. -/
theorem IntegralRepresentation.oscillatory_rotate (x r : ℝ) :
    exp (((π / 6 : ℝ) : ℂ) * I) *
        IntegralRepresentation.oscillatory x (r * exp (((π / 6 : ℝ) : ℂ) * I)) =
      I * (exp (((-π / 3 : ℝ) : ℂ) * I) *
        IntegralRepresentation.kernel x (r * exp (((-π / 3 : ℝ) : ℂ) * I))) := by
  set u := exp (((π / 6 : ℝ) : ℂ) * I)
  have hu3 : u ^ 3 = I := IntegralRepresentation.exp_sixth_cube
  rw [IntegralRepresentation.exp_neg_third, IntegralRepresentation.oscillatory,
      IntegralRepresentation.kernel]
  have e1 : I * (((r : ℂ) * u) ^ 3 / 3 + (x : ℂ) * (r * u)) = -(r : ℂ) ^ 3 / 3 + I * x * r * u := by
    rw [mul_pow, hu3]; linear_combination (r : ℂ) ^ 3 / 3 * I_sq
  have e2 : ((r : ℂ) * (-I * u)) ^ 3 / 3 - (x : ℂ) * (r * (-I * u)) =
      -(r : ℂ) ^ 3 / 3 + I * x * r * u := by
    rw [mul_pow, mul_pow, hu3]
    linear_combination (-(r : ℂ) ^ 3 / 3 * (I ^ 2 - 1)) * I_sq
  rw [e1, e2]
  linear_combination (u * exp (-(r : ℂ) ^ 3 / 3 + I * x * r * u)) * I_sq

/-- `∫₀^b e^{-ay} dy ≤ 1/a`. -/
theorem IntegralRepresentation.integral_exp_neg_le {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ y in (0 : ℝ)..b, Real.exp (-(a * y)) ≤ 1 / a := by
  have hd : ∀ y ∈ uIcc 0 b,
      HasDerivAt (fun y => -Real.exp (-(a * y)) / a) (Real.exp (-(a * y))) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => -(a * y)) (-(a * 1)) y :=
        ((hasDerivAt_id' y).const_mul a).neg
    have := (h1.exp.neg).div_const a
    refine this.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := Real.exp_pos (-(a * b))
  simp only [mul_zero, neg_zero, Real.exp_zero]
  rw [div_sub_div_same, div_le_div_iff_of_pos_right ha]
  linarith

/-- The norm of the oscillatory integrand on the arc. -/
theorem IntegralRepresentation.norm_oscillatory_arc (x R y : ℝ) :
    ‖I * R * exp (y * I) * IntegralRepresentation.oscillatory x (R * exp (y * I))‖ =
      |R| * Real.exp (-(R ^ 3 * Real.sin (3 * y) / 3 + x * R * Real.sin y)) := by
  rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    norm_exp_ofReal_mul_I, mul_one, IntegralRepresentation.oscillatory, norm_exp]
  congr 2
  have h3 : ((R : ℂ) * exp (y * I)) ^ 3 = ((R ^ 3 : ℝ) : ℂ) * exp (((3 * y : ℝ) : ℂ) * I) := by
    rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf
  rw [h3]
  simp only [mul_re, I_re, I_im, add_im, div_ofNat_im, mul_im, ofReal_re, ofReal_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_mul, one_mul, add_re, div_ofNat_re]
  ring

/-- Jordan-type bound for the arc `0 ≤ arg t ≤ π/6`, `|t| = R`. -/
theorem IntegralRepresentation.arc_bound (x : ℝ) {R : ℝ} (hR : 1 ≤ R) (hRx : 6 * |x| ≤ R ^ 2) :
    ‖∫ y in (0 : ℝ)..(π / 6), I * R * exp (y * I) *
        IntegralRepresentation.oscillatory x (R * exp (y * I))‖ ≤
      π / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hpi := Real.pi_pos
  set a := R ^ 3 / π with ha
  have ha0 : 0 < a := by positivity
  have hbound : ∀ y ∈ Ioc (0 : ℝ) (π / 6),
      ‖I * R * exp (y * I) * IntegralRepresentation.oscillatory x (R * exp (y * I))‖ ≤ R *
          Real.exp (-(a * y)) := by
    intro y hy
    rw [IntegralRepresentation.norm_oscillatory_arc, abs_of_pos hR0]
    gcongr
    have hy0 : 0 ≤ y := hy.1.le
    have hs : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [hy.2])
    have hs2 : Real.sin y ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hy.2
    have h3 : Real.sin y ≤ Real.sin (3 * y) := by
      have hsq : Real.sin y ^ 2 ≤ 1 / 4 := by nlinarith
      rw [Real.sin_three_mul];
          nlinarith [mul_nonneg hs (by linarith : (0 : ℝ) ≤ 1 / 4 - Real.sin y ^ 2)]
    have hj : 2 / π * (3 * y) ≤ Real.sin (3 * y) :=
        Real.mul_le_sin (by linarith) (by linarith [hy.2])
    have hxr : -(x * R * Real.sin y) ≤ R ^ 3 / 6 * Real.sin (3 * y) := by
      have h1 : -(x * R * Real.sin y) ≤ |x| * R * Real.sin (3 * y) := by
        have : -(x * R * Real.sin y) ≤ |x| * R * Real.sin y := by
          have := neg_abs_le x
          nlinarith [mul_nonneg hR0.le hs]
        refine this.trans ?_
        gcongr
      refine h1.trans ?_
      have hs3 : 0 ≤ Real.sin (3 * y) := hs.trans h3
      have : |x| * R ≤ R ^ 3 / 6 := by nlinarith
      nlinarith
    have : a * y = R ^ 3 / 6 * (2 / π * (3 * y)) := by rw [ha]; field_simp; ring
    rw [this]
    nlinarith [pow_pos hR0 3]
  calc _ ≤ ∫ y in (0 : ℝ)..(π / 6), R * Real.exp (-(a * y)) :=
        intervalIntegral.norm_integral_le_of_norm_le (by positivity)
          (Eventually.of_forall hbound) (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = R * ∫ y in (0 : ℝ)..(π / 6), Real.exp (-(a * y)) := intervalIntegral.integral_const_mul _ _
    _ ≤ R * (1 / a) := by gcongr; exact IntegralRepresentation.integral_exp_neg_le ha0 _
    _ = π / R ^ 2 := by rw [ha]; field_simp

/-- `∫₀^R e^{i(t³/3+xt)} dt → i w(x)`. -/
theorem IntegralRepresentation.tendsto_oscillatory (x : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, IntegralRepresentation.oscillatory x t) atTop
        (𝓝 (I * IntegralRepresentation.w x)) := by
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ w, HasDerivAt G (IntegralRepresentation.oscillatory x w) w := by
    have hd : Differentiable ℂ (IntegralRepresentation.oscillatory x) := by
        unfold IntegralRepresentation.oscillatory; fun_prop
    obtain ⟨g, hg⟩ := hd.isExactOn_univ
    exact ⟨g, fun w => hg w (mem_univ w)⟩
  set u := exp (((π / 6 : ℝ) : ℂ) * I)
  have hsplit : ∀ R : ℝ, ∫ t in (0 : ℝ)..R, IntegralRepresentation.oscillatory x t =
      (∫ r in (0 : ℝ)..R, u * IntegralRepresentation.oscillatory x (r * u)) -
        ∫ y in (0 : ℝ)..(π / 6), I * R * exp (y * I) *
            IntegralRepresentation.oscillatory x (R * exp (y * I)) := by
    intro R
    have h1 := IntegralRepresentation.integral_segment hG
        (IntegralRepresentation.continuous_oscillatory x) 1 0 R
    have h2 := IntegralRepresentation.integral_segment hG
        (IntegralRepresentation.continuous_oscillatory x) u 0 R
    have h3 := IntegralRepresentation.integral_arc hG
        (IntegralRepresentation.continuous_oscillatory x) R 0 (π / 6)
    simp only [one_mul, mul_one, ofReal_zero, zero_mul] at h1 h2 h3
    rw [h1, h2, h3, exp_zero, mul_one]
    ring
  have hint : IntegrableOn
      (fun r : ℝ => u * IntegralRepresentation.oscillatory x (r * u)) (Ioi 0) := by
    have := (IntegralRepresentation.integral_ray x (-π / 3) (-1) (by push_cast; ring)).const_mul I
    exact IntegrableOn.congr_fun this
        (fun r _ => (IntegralRepresentation.oscillatory_rotate x r).symm) measurableSet_Ioi
  have hseg := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hval : ∫ r in Ioi (0 : ℝ), u * IntegralRepresentation.oscillatory x (r * u) = I *
      IntegralRepresentation.w x := by
    rw [IntegralRepresentation.w, rayIntegral, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ =>
        IntegralRepresentation.oscillatory_rotate x r
  rw [hval] at hseg
  have harc : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..(π / 6),
      I * R * exp (y * I) *
          IntegralRepresentation.oscillatory x (R * exp (y * I))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => π / R ^ 2) ?_
      ((tendsto_const_nhds (x := π)).div_atTop (tendsto_pow_atTop two_ne_zero))
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (6 * |x| + 1)] with R hR hR'
    refine IntegralRepresentation.arc_bound x hR ?_
    nlinarith [abs_nonneg x]
  simpa [hsplit] using hseg.sub harc


/-- The oscillatory integrand on the real axis. -/
theorem IntegralRepresentation.oscillatory_ofReal (x t : ℝ) :
    IntegralRepresentation.oscillatory x t = exp (((t ^ 3 / 3 + x * t : ℝ) : ℂ) * I) := by
  rw [IntegralRepresentation.oscillatory]; congr 1; push_cast; ring

/-- The cosine integral is the real part of the oscillatory integral. -/
theorem IntegralRepresentation.integral_cos (x R : ℝ) :
    ∫ t in (0 : ℝ)..R, (Real.cos (t ^ 3 / 3 + x * t) : ℂ) =
      (((∫ t in (0 : ℝ)..R, IntegralRepresentation.oscillatory x t).re : ℝ) : ℂ) := by
  have h := intervalIntegral.intervalIntegral_re (μ := volume) (a := 0) (b := R)
    (f := fun t : ℝ => IntegralRepresentation.oscillatory x t)
    (Continuous.intervalIntegrable
        ((IntegralRepresentation.continuous_oscillatory x).comp continuous_ofReal) _ _)
  simp only [RCLike.re_to_complex] at h
  rw [intervalIntegral.integral_ofReal, ← h]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [IntegralRepresentation.oscillatory_ofReal, exp_ofReal_mul_I_re]

/-- The sine integral is the imaginary part of the oscillatory integral. -/
theorem IntegralRepresentation.integral_sin (x R : ℝ) :
    ∫ t in (0 : ℝ)..R, (Real.sin (t ^ 3 / 3 + x * t) : ℂ) =
      (((∫ t in (0 : ℝ)..R, IntegralRepresentation.oscillatory x t).im : ℝ) : ℂ) := by
  have h := intervalIntegral.intervalIntegral_im (μ := volume) (a := 0) (b := R)
    (f := fun t : ℝ => IntegralRepresentation.oscillatory x t)
    (Continuous.intervalIntegrable
        ((IntegralRepresentation.continuous_oscillatory x).comp continuous_ofReal) _ _)
  simp only [RCLike.im_to_complex] at h
  rw [intervalIntegral.integral_ofReal, ← h]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [IntegralRepresentation.oscillatory_ofReal, exp_ofReal_mul_I_im]

/-- `Ai(x) = π⁻¹ ∫₀^∞ cos(t³/3 + xt) dt` for real `x`, as an improper integral
(DLMF 9.5.1). -/
@[dlmf 9.5.E1]
theorem airyAi_cos_integral (x : ℝ) :
    HasIntegralAtTop (fun t : ℝ => (Real.cos (t ^ 3 / 3 + x * t) : ℂ)) 0 (π * airyAi x) := by
  refine ⟨fun R _ => Continuous.intervalIntegrable (by fun_prop) _ R, ?_⟩
  rw [IntegralRepresentation.pi_airyAi]
  simp_rw [IntegralRepresentation.integral_cos]
  have h := ((continuous_ofReal.comp continuous_re).tendsto _).comp
      (IntegralRepresentation.tendsto_oscillatory x)
  have hv : ((-(IntegralRepresentation.w x).im : ℝ) : ℂ) =
      (ofReal ∘ re) (I * IntegralRepresentation.w x) := by simp
  rw [hv]; exact h

/-- `Bi(x) = π⁻¹ ∫₀^∞ (exp(-t³/3 + xt) + sin(t³/3 + xt)) dt` for real `x`, the first
integral absolutely convergent and the second improper (DLMF 9.5.3). -/
@[dlmf 9.5.E3]
theorem airyBi_real_integral (x : ℝ) :
    IntegrableOn (fun t : ℝ => exp (-(t : ℂ) ^ 3 / 3 + x * t)) (Ioi 0) ∧
      HasIntegralAtTop (fun t : ℝ => (Real.sin (t ^ 3 / 3 + x * t) : ℂ)) 0
        (π * airyBi x - ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 + x * t)) := by
  refine ⟨(scorerHi_exp_integral x).1, ?_⟩
  refine ⟨fun R _ => Continuous.intervalIntegrable (by fun_prop) _ R, ?_⟩
  rw [IntegralRepresentation.pi_airyBi]
  simp_rw [IntegralRepresentation.integral_sin]
  have h := ((continuous_ofReal.comp continuous_im).tendsto _).comp
      (IntegralRepresentation.tendsto_oscillatory x)
  have hv : (((IntegralRepresentation.w x).re : ℝ) : ℂ) =
      (ofReal ∘ im) (I * IntegralRepresentation.w x) := by simp
  rw [hv]; exact h


/-- `Gi(x) = π⁻¹ ∫₀^∞ sin(t³/3 + xt) dt` for real `x`, as an improper integral
(DLMF 9.12.19). -/
@[dlmf 9.12.E19]
theorem scorerGi_sin_integral (x : ℝ) :
    HasIntegralAtTop (fun t : ℝ => (Real.sin (t ^ 3 / 3 + x * t) : ℂ)) 0 (π * scorerGi x) := by
  have h := (airyBi_real_integral x).2
  rw [scorerGi, mul_sub, (scorerHi_exp_integral x).2, mul_div_cancel₀ _
    (ofReal_ne_zero.mpr Real.pi_ne_zero)]
  exact h

/-- `Ai(-x) = (√x/π) ∫_{-1}^∞ cos(x^{3/2}(t³/3 + t² - 2/3)) dt` for `x > 0`, as an
improper integral (DLMF 9.5.2). -/
@[dlmf 9.5.E2]
theorem airyAi_neg_cos_integral {x : ℝ} (hx : 0 < x) :
    HasIntegralAtTop (fun t : ℝ => (Real.cos (x ^ (3 / 2 : ℝ) * (t ^ 3 / 3 + t ^ 2 - 2 / 3)) : ℂ))
      (-1) (π / Real.sqrt x * airyAi (-x)) := by
  set c := Real.sqrt x with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr hx
  have hcx : c ^ 2 = x := Real.sq_sqrt hx.le
  refine ⟨fun R _ => Continuous.intervalIntegrable (by fun_prop) _ R, ?_⟩
  have h1 := (airyAi_cos_integral (-x)).tendsto
  have hsub : ∀ R : ℝ, ∫ t in (-1 : ℝ)..R,
      (Real.cos (x ^ (3 / 2 : ℝ) * (t ^ 3 / 3 + t ^ 2 - 2 / 3)) : ℂ) =
      (c : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(c * R + c), (Real.cos (s ^ 3 / 3 + -x * s) : ℂ) := by
    intro R
    have h := intervalIntegral.integral_comp_mul_add
      (fun s : ℝ => (Real.cos (s ^ 3 / 3 + -x * s) : ℂ)) hc0.ne' c (a := -1) (b := R)
    rw [show c * -1 + c = 0 by ring] at h
    rw [← ofReal_inv, ← Complex.real_smul, ← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 2
    rw [rpow_three_halves_eq hx.le, ← hc, ← hcx]
    ring
  simp_rw [hsub]
  have h2 := h1.comp ((tendsto_id.const_mul_atTop hc0).atTop_add (tendsto_const_nhds (x := c)))
  have h3 := h2.const_mul (c : ℂ)⁻¹
  convert h3 using 2
  · simp
  · push_cast
    ring

end DLMF.Airy
