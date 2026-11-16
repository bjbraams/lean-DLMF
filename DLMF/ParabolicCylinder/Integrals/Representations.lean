/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.IntegralTools
public import DLMF.ParabolicCylinder.ContourTools
public import DLMF.ParabolicCylinder.ProductTools
public import DLMFMathlib.Analysis.ODE.SymmetricSquare

/-!
# Real and contour representations of parabolic cylinder functions

The horizontal, vertical, Hankel and Barnes representations of `U(a,z)` and `V(a,z)`
follow DLMF §12.5. Principal powers and straight separating contours retain their
stated parameter ranges. The public API includes the normalized negative Hankel loop.

## Main results

* `parabolicCylinderU_vertical_integral`: the vertical contour formula for `U`.
* `parabolicCylinderV_horizontal_integral`: the horizontal contour formula for `V`.
* `parabolicCylinderU_hankel_integral`: the normalized Hankel contour formula.
* `parabolicCylinderU_barnes_integral` and `parabolicCylinderV_barnes_integral`:
  separating-contour Barnes representations.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => z*exp (-z^2/4)/Gamma
(a/2+1/4)*((t:ℂ)^(a/2-3/4)*exp (-t)*(z^2+2*t)^(-a/2-3/4))) 0 (parabolicCylinderU a z)`. -/
@[dlmf 12.5.E2]
theorem parabolicCylinderU_integral_2 {a z : ℂ} (ha : -1/2 < a.re) (hz : 0 < z.re) :
    HasIntegralAtTop (fun t : ℝ => z*exp (-z^2/4)/Gamma
        (a/2+1/4)*((t:ℂ)^(a/2-3/4)*exp (-t)*(z^2+2*t)^(-a/2-3/4))) 0 (parabolicCylinderU a z) := by
  have hα : 0 < (a/2+1/4).re := by simp; linarith
  have hv : parabolicCylinderU a z = z * exp (-z^2/4) / Gamma (a/2+1/4) *
      CylinderIntegrals.laplaceIntegral (a/2+1/4) (-a/2-3/4) (z^2) :=
      by
    refine CylinderIntegrals.eq_of_real (f := parabolicCylinderU a)
      (g := fun z => z * exp (-z^2/4) / Gamma (a/2+1/4) *
          CylinderIntegrals.laplaceIntegral (a/2+1/4) (-a/2-3/4) (z^2))
      (parabolicCylinderU_entire a).differentiableOn ?_
          (fun x hx => CylinderIntegrals.U_real_2 ha hx) hz
    exact ((differentiableOn_id.mul
        (differentiableOn_id.pow 2 |>.neg.div_const 4 |>.cexp)).div_const _).mul
      (CylinderIntegrals.differentiableOn_comp hα _)
  have hI := CylinderIntegrals.integrableOn_laplaceIntegrand hα (-a/2-3/4)
      (CylinderIntegrals.sq_mem_slitPlane hz)
  rw [show a/2+1/4-1 = a/2-3/4 by ring] at hI
  have T := intervalIntegral_tendsto_integral_Ioi 0 (hI.const_mul (z*exp (-z^2/4)/Gamma (a/2+1/4)))
      tendsto_id
  rw [integral_const_mul] at T
  unfold HasIntegralAtTop
  rw [hv]
  unfold CylinderIntegrals.laplaceIntegral
  rw [show a/2+1/4-1 = a/2-3/4 by ring]
  exact T

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => exp (-z^2/4)/Gamma
(a/2+3/4)*((t:ℂ)^(a/2-1/4)*exp (-t)*(z^2+2*t)^(-a/2-1/4))) 0 (parabolicCylinderU a z)`. -/
@[dlmf 12.5.E3]
theorem parabolicCylinderU_integral_3 {a z : ℂ} (ha : -3/2 < a.re) (hz : 0 < z.re) :
    HasIntegralAtTop (fun t : ℝ => exp (-z^2/4)/Gamma
        (a/2+3/4)*((t:ℂ)^(a/2-1/4)*exp (-t)*(z^2+2*t)^(-a/2-1/4))) 0 (parabolicCylinderU a z) := by
  have hα : 0 < (a/2+3/4).re := by simp; linarith
  have hv : parabolicCylinderU a z = exp (-z^2/4) / Gamma (a/2+3/4) *
      CylinderIntegrals.laplaceIntegral (a/2+3/4) (-a/2-1/4) (z^2) := by
    refine CylinderIntegrals.eq_of_real (f := parabolicCylinderU a)
      (g := fun z => exp (-z^2/4) / Gamma (a/2+3/4) *
          CylinderIntegrals.laplaceIntegral (a/2+3/4) (-a/2-1/4) (z^2))
      (parabolicCylinderU_entire a).differentiableOn ?_
          (fun x hx => CylinderIntegrals.U_real_3 ha hx) hz
    exact ((differentiableOn_id.pow 2 |>.neg.div_const 4 |>.cexp).div_const _).mul
      (CylinderIntegrals.differentiableOn_comp hα _)
  have hI := CylinderIntegrals.integrableOn_laplaceIntegrand hα (-a/2-1/4)
      (CylinderIntegrals.sq_mem_slitPlane hz)
  rw [show a/2+3/4-1 = a/2-1/4 by ring] at hI
  have T := intervalIntegral_tendsto_integral_Ioi 0 (hI.const_mul (exp (-z^2/4)/Gamma (a/2+3/4)))
      tendsto_id
  rw [integral_const_mul] at T
  unfold HasIntegralAtTop
  rw [hv]
  unfold CylinderIntegrals.laplaceIntegral
  rw [show a/2+3/4-1 = a/2-1/4 by ring]
  exact T

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => (Real.sqrt
(2/π):ℂ)*exp (z^2/4)*((t:ℂ)^(-a-1/2)*exp (-t^2/2)*cos (z*t+(a/2+1/4)*π))) 0 (parabolicCylinderU a
z)`. -/
@[dlmf 12.5.E4]
theorem parabolicCylinderU_integral_4 {a : ℂ} (ha : a.re < 1/2) (z : ℂ) :
    HasIntegralAtTop (fun t : ℝ => (Real.sqrt (2/π):ℂ)*exp
        (z^2/4)*((t:ℂ)^(-a-1/2)*exp (-t^2/2)*cos (z*t+(a/2+1/4)*π))) 0
            (parabolicCylinderU a z) := by
  have hc : -1 < (-a-1/2).re := by simp; linarith
  have ha' : -1/2 < (-a).re := by simp; linarith
  have han : ∀ n : ℕ, a ≠ n+1/2 := fun n h => by
    have := congrArg Complex.re h; simp at this; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hΓ : Gamma (1/2 - a) ≠ 0 := Complex.Gamma_ne_zero fun n h => han n (by linear_combination -h)
  set θ : ℂ := (a/2+1/4)*π with hθ
  set K : ℂ := (Real.sqrt (2/π):ℂ)*exp (z^2/4)/2 with hK
  set gp := fun t : ℝ => (t : ℂ) ^ (-a-1/2) * exp (-(t : ℂ) ^ 2 / 2 - (-I*z) * t)
  set gm := fun t : ℝ => (t : ℂ) ^ (-a-1/2) * exp (-(t : ℂ) ^ 2 / 2 - (I*z) * t)
  have ip : IntegrableOn gp (Ioi 0) := integrableOn_pcfIntegrand hc (-I*z)
  have im : IntegrableOn gm (Ioi 0) := integrableOn_pcfIntegrand hc (I*z)
  have hf : (fun t : ℝ => (Real.sqrt (2/π):ℂ)*exp
      (z^2/4)*((t:ℂ)^(-a-1/2)*exp (-t^2/2)*cos (z*t+(a/2+1/4)*π))) =
      fun t => K * (exp (I*θ) * gp t + exp (-I*θ) * gm t) := by
    funext t
    simp only [K, gp, gm, θ, Complex.cos]
    have e1 : exp (I*((a/2+1/4)*π)) * exp (-(t:ℂ)^2/2 - -I*z*t) = exp (-(t:ℂ)^2/2) * exp
        ((z*t+(a/2+1/4)*π)*I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have e2 : exp (-I*((a/2+1/4)*π)) * exp (-(t:ℂ)^2/2 - I*z*t) = exp (-(t:ℂ)^2/2) * exp
        (-(z*t+(a/2+1/4)*π)*I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination (-(Real.sqrt (2/π):ℂ)*exp (z^2/4)/2 * (t:ℂ)^(-a-1/2)) * (e1 + e2)
  have hp := parabolicCylinderU_eq_integral ha' (-I*z)
  have hm := parabolicCylinderU_eq_integral ha' (I*z)
  rw [show (1/2:ℂ) + -a = 1/2 - a by ring, show (-a) - 1/2 = -a-1/2 by ring] at hp hm
  have hsq : (-I*z)^2 = -z^2 := by rw [mul_pow, neg_pow, I_sq]; ring
  have hsq' : (I*z)^2 = -z^2 := by rw [mul_pow, I_sq]; ring
  rw [hsq] at hp; rw [hsq'] at hm
  have hconn := parabolicCylinderU_rotated_connection_pos han z
  unfold HasIntegralAtTop
  rw [hf]
  have H : IntegrableOn (fun t => K*(exp (I*θ)*gp t + exp (-I*θ)*gm t)) (Ioi 0) :=
    ((ip.const_mul (exp (I*θ))).add (im.const_mul (exp (-I*θ)))).const_mul K
  have T := intervalIntegral_tendsto_integral_Ioi 0 H tendsto_id
  suffices hv : ∫ t in Ioi (0:ℝ), K*(exp (I*θ)*gp t + exp (-I*θ)*gm t) = parabolicCylinderU a z by
    rw [← hv]; exact T
  rw [integral_const_mul, integral_add (ip.const_mul _) (im.const_mul _), integral_const_mul,
      integral_const_mul]
  have hs : (Real.sqrt (2/π):ℂ) * Real.sqrt (2*π) = 2 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), show 2/π*(2*π) = 2^2 by field_simp,
      Real.sqrt_sq (by norm_num)]; norm_num
  have he : exp (-(-z^2)/4) * exp (-z^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have he2 : exp (z^2/4) * exp (-z^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have hIp : ∫ t in Ioi (0:ℝ), gp t = Gamma (1/2-a) * exp (-z^2/4) *
      parabolicCylinderU (-a) (-I*z) := by
    rw [hp, show ∀ X : ℂ, Gamma (1/2-a) * exp (-z^2/4) * (exp (- -z^2/4) / Gamma (1/2-a) * X) =
      (exp (- -z^2/4) * exp (-z^2/4)) * X from fun X => by
        rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_iff hΓ]; ring, he, one_mul]
  have hIm : ∫ t in Ioi (0:ℝ), gm t = Gamma (1/2-a) * exp (-z^2/4) *
      parabolicCylinderU (-a) (I*z) := by
    rw [hm, show ∀ X : ℂ, Gamma (1/2-a) * exp (-z^2/4) * (exp (- -z^2/4) / Gamma (1/2-a) * X) =
      (exp (- -z^2/4) * exp (-z^2/4)) * X from fun X => by
        rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_iff hΓ]; ring, he, one_mul]
  rw [hIp, hIm, hK]
  have q1 : exp (-I*θ) = exp (-1*I*π*(a/2+1/4)) := by rw [hθ]; congr 1; ring
  have q2 : exp (I*θ) = exp (1*I*π*(a/2+1/4)) := by rw [hθ]; congr 1; ring
  rw [q1, q2, show (1:ℂ)*I*z = I*z by ring, show (-1:ℂ)*I*z = -I*z by ring] at *
  linear_combination (Real.sqrt (2/π):ℂ)/2 *
      (Gamma (1/2-a) * (exp (1*I*π*(a/2+1/4)) * parabolicCylinderU (-a) (-I*z) +
          exp (-1*I*π*(a/2+1/4)) * parabolicCylinderU
      (-a) (I*z))) * he2 - (Real.sqrt (2/π):ℂ)/2 * hconn + parabolicCylinderU a z / 2 * hs

/-- Identity under the stated parameter and domain assumptions: `HasIntegralWholeLine (fun y : ℝ
=> let t : ℂ := c+y*I; exp (z^2/4)/Real.sqrt (2*π)*exp (-z*t+t^2/2)*t^(-a-1/2)) (parabolicCylinderU
a z)`. -/
@[dlmf 12.5.E6]
theorem parabolicCylinderU_vertical_integral (a z : ℂ) {c : ℝ} (hc : 0 < c) :
    HasIntegralWholeLine
        (fun y : ℝ => let t : ℂ := c+y*I; exp (z^2/4)/Real.sqrt (2*π)*exp (-z*t+t^2/2)*t^(-a-1/2))
        (parabolicCylinderU a z) := by
  set K : ℂ := exp (z^2/4)/Real.sqrt (2*π)
  have hfun : (fun y : ℝ => let t : ℂ := c+y*I; exp (z^2/4)/Real.sqrt (2*π)*exp
      (-z*t+t^2/2)*t^(-a-1/2)) =
      fun y : ℝ => K * (exp (-z*((c:ℂ)+y*I) + ((c:ℂ)+y*I)^2/2) * ((c:ℂ)+y*I)^(-a-1/2)) := by
    funext y; simp only [K]; ring
  have h := CylinderIntegrals.hasIntegralWholeLine
      ((CylinderContour.vertical_integrable z (-a-1/2) hc).const_mul K)
  have hs : (Real.sqrt (2*π) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have he : exp (z^2/4) * exp (-z^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  rw [integral_const_mul, CylinderContour.vertical a z hc] at h
  rw [hfun]
  convert h using 1
  rw [show K * ((Real.sqrt (2*π) : ℂ) * exp (-z^2/4) * parabolicCylinderU a z) =
      (exp (z^2/4) * exp (-z^2/4)) * parabolicCylinderU a z *
          ((Real.sqrt (2*π) : ℂ) / Real.sqrt (2*π)) by
    simp only [K]; ring, he, div_self hs]
  ring

/-- Identity under the stated parameter and domain assumptions: `∃ u v : ℂ, HasIntegralWholeLine
(fun x : ℝ => let t : ℂ := x-c*I; exp (-z^2/4)/(2*π)*exp (z*t-t^2/2)*t^(a-1/2)) u ∧
HasIntegralWholeLine (fun x : ℝ => let t : ℂ := x+c*I; exp (-z^2/4)/(2*π)*exp
(z*t-t^2/2)*t^(a-1/2)) v ∧ u+v=parabolicCylinderV a z`. -/
@[dlmf 12.5.E7]
theorem parabolicCylinderV_horizontal_integral (a z : ℂ) {c : ℝ} (hc : 0 < c) :
    ∃ u v : ℂ, HasIntegralWholeLine
        (fun x : ℝ => let t : ℂ := x-c*I; exp (-z^2/4)/(2*π)*exp (z*t-t^2/2)*t^(a-1/2)) u ∧
        HasIntegralWholeLine
        (fun x : ℝ => let t : ℂ := x+c*I; exp (-z^2/4)/(2*π)*exp (z*t-t^2/2)*t^(a-1/2)) v ∧
            u+v=parabolicCylinderV
        a z := by
  set K : ℂ := exp (-z^2/4)/(2*π)
  obtain ⟨hiu, hvu⟩ := CylinderContour.horizontal_upper a z hc
  obtain ⟨hil, hvl⟩ := CylinderContour.horizontal_lower a z hc
  have fl : (fun x : ℝ => let t : ℂ := x-c*I; exp (-z^2/4)/(2*π)*exp (z*t-t^2/2)*t^(a-1/2)) =
      fun x : ℝ => K * (exp (z*((x:ℂ)-c*I) - ((x:ℂ)-c*I)^2/2) * ((x:ℂ)-c*I)^(a-1/2)) := by
    funext x; simp only [K]; ring
  have fu : (fun x : ℝ => let t : ℂ := x+c*I; exp (-z^2/4)/(2*π)*exp (z*t-t^2/2)*t^(a-1/2)) =
      fun x : ℝ => K * (exp (z*((x:ℂ)+c*I) - ((x:ℂ)+c*I)^2/2) * ((x:ℂ)+c*I)^(a-1/2)) := by
    funext x; simp only [K]; ring
  refine ⟨_, _, fl ▸ CylinderIntegrals.hasIntegralWholeLine (hil.const_mul K),
    fu ▸ CylinderIntegrals.hasIntegralWholeLine (hiu.const_mul K), ?_⟩
  rw [fl, fu, integral_const_mul, integral_const_mul, hvl, hvu]
  have hV1 := parabolicCylinderV_eq_mul_I a z
  have hV2 := parabolicCylinderV_eq_mul_neg_I a z
  have hsum : 2 * parabolicCylinderV a z = (Real.sqrt (2/π):ℂ) *
      (exp (-I*π*(a/2-1/4)) * parabolicCylinderU (-a) (I*z) +
      exp (I*π*(a/2-1/4)) * parabolicCylinderU (-a) (-I*z)) := by
    linear_combination hV1 + hV2
  have hs : (Real.sqrt (2*π) : ℂ) * (Real.sqrt (2/π) : ℂ) = 2 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show 2*π*(2/π) = 2^2 by field_simp,
      Real.sqrt_sq (by norm_num)]; norm_num
  have he : exp (-z^2/4) * exp (z^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt (2*π) : ℂ)^2 = 2*π := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hc' : (Real.sqrt (2*π) : ℂ)/(2*π) = (Real.sqrt (2/π) : ℂ)/2 := by
    rw [div_eq_div_iff (by simp) two_ne_zero]
    linear_combination (-(Real.sqrt (2*π) : ℂ)) * hs + (Real.sqrt (2/π) : ℂ) * hsq
  rw [show K * (exp (-I*π*(a/2-1/4)) *
      ((Real.sqrt (2*π) : ℂ) * exp (z^2/4) * parabolicCylinderU (-a) (I*z))) +
      K * (exp (I*π*(a/2-1/4)) *
          ((Real.sqrt (2*π) : ℂ) * exp (z^2/4) * parabolicCylinderU (-a) (-I*z))) =
      (exp (-z^2/4) * exp (z^2/4)) * ((Real.sqrt (2*π) : ℂ)/(2*π)) *
        (exp (-I*π*(a/2-1/4)) * parabolicCylinderU (-a) (I*z) + exp (I*π*(a/2-1/4)) *
            parabolicCylinderU (-a) (-I*z)) by
    simp only [K]; ring, he, one_mul, hc']
  linear_combination (-1/2:ℂ) * hsum

/-- Hankel loop from negative infinity below the cut around zero to negative infinity above. -/
@[expose]
def pcfNegativeLoop (a z : ℂ) (r R : ℝ) : ℂ :=
  (∫ t : ℝ in r..R, exp (-z*t-t^2/2)*exp ((a-1/2)*(Real.log t-π*I))) +
      (∫ θ : ℝ in -π..π, let t := r*exp (I*θ); exp (z*t-t^2/2)*exp ((a-1/2)*(Real.log r+I*θ))*I*t) -
      (∫ t : ℝ in r..R, exp (-z*t-t^2/2)*exp ((a-1/2)*(Real.log t+π*I)))

/-- The map `(fun R => Gamma (1/2-a)/(2*π*I)*exp (-z^2/4)*pcfNegativeLoop a z r R)` tends to `(𝓝
(parabolicCylinderU a z))` along `atTop`. -/
@[dlmf 12.5.E5]
theorem parabolicCylinderU_hankel_integral {a : ℂ} (ha : ∀ n : ℕ, a ≠ n+1/2) (z : ℂ)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun R => Gamma (1/2-a)/(2*π*I)*exp (-z^2/4)*pcfNegativeLoop a z r R) atTop
        (𝓝 (parabolicCylinderU a z)) := by
  have hΓ : Gamma (1/2 - a) ≠ 0 := Complex.Gamma_ne_zero fun n h => ha n (by linear_combination -h)
  have hT := ((intervalIntegral_tendsto_integral_Ioi r
      (CylinderContour.laplaceIntegrand_integrableOn a z hr)
    tendsto_id).const_mul (CylinderContour.jump a)).add_const (CylinderContour.circleIntegral a z r)
  rw [CylinderContour.loop_value a z hr] at hT
  have hev : (fun R => CylinderContour.jump a *
      (∫ t in r..id R, CylinderContour.laplaceIntegrand a z t) +
      CylinderContour.circleIntegral a z r) =ᶠ[atTop]
      (fun R => pcfNegativeLoop a z r R) := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact (CylinderContour.loop_eq a z hr hR).symm
  have hT' := (hT.congr' hev).const_mul (Gamma (1/2-a)/(2*π*I)*exp (-z^2/4))
  have hv : Gamma (1/2-a)/(2*π*I)*exp (-z^2/4) *
      (2*π*I * exp (z^2/4) * parabolicCylinderU a z * (Gamma (1/2-a))⁻¹) =
      parabolicCylinderU a z := by
    have he : exp (-z^2/4) * exp (z^2/4) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
    have hπ : (2*π*I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [show Gamma (1/2-a)/(2*π*I)*exp (-z^2/4) *
        (2*π*I * exp (z^2/4) * parabolicCylinderU a z * (Gamma (1/2-a))⁻¹) =
      (Gamma (1/2-a) * (Gamma (1/2-a))⁻¹) * ((2*π*I)/(2*π*I)) * (exp (-z^2/4) * exp (z^2/4)) *
          parabolicCylinderU
          a z by
        ring, mul_inv_cancel₀ hΓ, div_self hπ, he]
    ring
  rw [hv] at hT'
  simpa only [mul_assoc] using hT'

/-- Straight separating Barnes contour; exceptional-parameter deformations need residue corrections.
This is stronger than DLMF, which assumes `a + 1/2 ≠ 0, -1, -2, …` (implied here by `0 < c` and
`2c < 1/2 + ℜ a`). -/
@[dlmf 12.5.E8]
theorem parabolicCylinderU_barnes_integral' {a z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 3*π/4) {c : ℝ}
    (hc : 0 < c) (hca : 2*c < 1/2+1*a.re) :
    HasIntegralWholeLine
      (fun y : ℝ => let t : ℂ := c+y*I; Gamma t*Gamma (1/2+1*a-2*t)*2^t*z^(2*t)*1)
      (2*π*Gamma (1/2+1*a)*(exp (z^2/4)*z^(a+1/2))*parabolicCylinderU a z) := by
  have hca' : 2*c < 1/2 + a.re := by simpa using hca
  have hfun : (fun y : ℝ => let t : ℂ := c+y*I; Gamma t*Gamma (1/2+1*a-2*t)*2^t*z^(2*t)*1) =
      CylinderIntegrals.barnesIntegrand a z c := rfl
  rw [hfun, ← CylinderIntegrals.barnesIntegrand_integral a hz0 hz hc hca']
  exact CylinderIntegrals.hasIntegralWholeLine
      (CylinderIntegrals.barnesIntegrand_integrable a hz0 hz hc hca')

/-- Straight separating Barnes contour; exceptional-parameter deformations need residue
corrections. -/
@[dlmf 12.5.E8]
theorem parabolicCylinderU_barnes_integral {a z : ℂ} (_ha : ∀ n : ℕ, 1*a ≠ -n-1/2) (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) {c : ℝ} (hc : 0 < c) (hca : 2*c < 1/2+1*a.re) :
    HasIntegralWholeLine
      (fun y : ℝ => let t : ℂ := c+y*I; Gamma t*Gamma (1/2+1*a-2*t)*2^t*z^(2*t)*1)
      (2*π*Gamma (1/2+1*a)*(exp (z^2/4)*z^(a+1/2))*parabolicCylinderU a z) :=
  parabolicCylinderU_barnes_integral' hz0 hz hc hca

/-- `arg (±i z) = arg z ± π/2` for `|arg z| < π/2`. -/
theorem CylinderIntegrals.arg_I_mul {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π/2) :
    arg (I*z) = arg z + π/2 ∧ arg (-I*z) = arg z - π/2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hz
  constructor
  · rw [arg_mul I_ne_zero hz0 (by rw [arg_I]; constructor <;> linarith), arg_I]; ring
  · rw [arg_mul (neg_ne_zero.mpr I_ne_zero) hz0 (by rw [arg_neg_I]; constructor <;> linarith),
      arg_neg_I]; ring

/-- `(±i z)^w = z^w e^{±iπw/2}` for `|arg z| < π/2`. -/
theorem CylinderIntegrals.I_mul_cpow {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π/2) (w : ℂ) :
    (I*z)^w = z^w * exp (π/2*I*w) ∧ (-I*z)^w = z^w * exp (-(π/2)*I*w) := by
  obtain ⟨ha1, ha2⟩ := CylinderIntegrals.arg_I_mul hz0 hz
  have hl1 : log (I*z) = log z + π/2*I := by
    apply Complex.ext
    · simp [log_re]
    · rw [log_im, ha1, add_im, log_im]; simp
  have hl2 : log (-I*z) = log z - π/2*I := by
    apply Complex.ext
    · simp [log_re]
    · rw [log_im, ha2, sub_im, log_im]; simp
  constructor
  · rw [cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hz0), cpow_def_of_ne_zero hz0, hl1,
      ← Complex.exp_add]; congr 1; ring
  · rw [cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz0),
      cpow_def_of_ne_zero hz0, hl2, ← Complex.exp_add]; congr 1; ring

/-- Straight separating Barnes contour; exceptional-parameter deformations need residue corrections.
This is stronger than DLMF, which assumes `-a + 1/2 ≠ 0, -1, -2, …` (implied here by `0 < c` and
`2c < 1/2 - ℜ a`). -/
@[dlmf 12.5.E9]
theorem parabolicCylinderV_barnes_integral' {a z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π/4) {c : ℝ}
    (hc : 0 < c) (hca : 2*c < 1/2+-1*a.re) :
    HasIntegralWholeLine
      (fun y : ℝ => let t : ℂ := c+y*I; Gamma t*Gamma (1/2+-1*a-2*t)*2^t*z^(2*t)*cos (π*t))
      (2*π*Gamma (1/2+-1*a)*((Real.sqrt (π/2):ℂ)*exp
          (-z^2/4)*z^(-a+1/2))*parabolicCylinderV a z) := by
  have hca' : 2*c < 1/2 + (-a).re := by simpa using hca
  have hz2 : |arg z| < π/2 := by linarith [Real.pi_pos]
  obtain ⟨ha1, ha2⟩ := CylinderIntegrals.arg_I_mul hz0 hz2
  have hp0 : I*z ≠ 0 := mul_ne_zero I_ne_zero hz0
  have hm0 : -I*z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz0
  have hpa : |arg (I*z)| < 3*π/4 := by
    rw [ha1]; obtain ⟨h1, h2⟩ := abs_lt.mp hz; rw [abs_lt]; constructor <;> linarith
  have hma : |arg (-I*z)| < 3*π/4 := by
    rw [ha2]; obtain ⟨h1, h2⟩ := abs_lt.mp hz; rw [abs_lt]; constructor <;> linarith
  have hfun : (fun y : ℝ => let t : ℂ := c+y*I; Gamma t*Gamma (1/2+-1*a-2*t)*2^t*z^(2*t)*cos (π*t))
      =
      fun y => (CylinderIntegrals.barnesIntegrand (-a) (I*z) c y +
          CylinderIntegrals.barnesIntegrand (-a) (-I*z) c y)/2 := by
    funext y
    simp only [CylinderIntegrals.barnesIntegrand]
    obtain ⟨e1, e2⟩ := CylinderIntegrals.I_mul_cpow hz0 hz2 (2*((c:ℂ)+y*I))
    rw [e1, e2, show (1/2:ℂ)+1*(-a) = 1/2+-1*a by ring, Complex.cos]
    have q1 : exp (π/2*I*(2*((c:ℂ)+y*I))) = exp (π*((c:ℂ)+y*I)*I) := by congr 1; ring
    have q2 : exp (-(π/2)*I*(2*((c:ℂ)+y*I))) = exp (-(π*((c:ℂ)+y*I))*I) := by congr 1; ring
    rw [q1, q2]; ring
  have i1 := CylinderIntegrals.barnesIntegrand_integrable (-a) hp0 hpa hc hca'
  have i2 := CylinderIntegrals.barnesIntegrand_integrable (-a) hm0 hma hc hca'
  rw [hfun]
  suffices hI : ∫ y, (CylinderIntegrals.barnesIntegrand (-a) (I*z) c y +
      CylinderIntegrals.barnesIntegrand (-a) (-I*z) c y)/2 =
      2*π*Gamma (1/2+-1*a)*((Real.sqrt (π/2):ℂ)*exp (-z^2/4)*z^(-a+1/2))*parabolicCylinderV a z by
    rw [← hI]; exact CylinderIntegrals.hasIntegralWholeLine ((i1.add i2).div_const 2)
  rw [integral_div, integral_add i1 i2,
      CylinderIntegrals.barnesIntegrand_integral (-a) hp0 hpa hc hca',
    CylinderIntegrals.barnesIntegrand_integral (-a) hm0 hma hc hca']
  have hV1 := parabolicCylinderV_eq_mul_I a z
  have hV2 := parabolicCylinderV_eq_mul_neg_I a z
  obtain ⟨f1, f2⟩ := CylinderIntegrals.I_mul_cpow hz0 hz2 (-a+1/2)
  rw [f1, f2, show (I*z)^2 = -z^2 by rw [mul_pow, I_sq]; ring,
    show (-I*z)^2 = -z^2 by rw [mul_pow, neg_sq, I_sq]; ring, show (1/2:ℂ)+1*(-a) = 1/2+-1*a by
                              ring]
  have hs : (Real.sqrt (π/2):ℂ) * (Real.sqrt (2/π):ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show π/2*(2/π) = 1 by field_simp]; simp
  have hq1 : exp (π/2*I*(-a+1/2)) = exp (-I*π*(a/2-1/4)) := by congr 1; ring
  have hq2 : exp (-(π/2)*I*(-a+1/2)) = exp (I*π*(a/2-1/4)) := by congr 1; ring
  rw [hq1, hq2]
  have hsum : 2 * parabolicCylinderV a z = (Real.sqrt (2/π):ℂ) *
      (exp (-I*π*(a/2-1/4)) * parabolicCylinderU (-a) (I*z) +
      exp (I*π*(a/2-1/4)) * parabolicCylinderU (-a) (-I*z)) := by
    linear_combination hV1 + hV2
  linear_combination (-(π * Gamma (1/2+-1*a) * exp (-z^2/4) * z^(-a+1/2) * (Real.sqrt (π/2):ℂ))) *
      hsum -
    (π * Gamma (1/2+-1*a) * exp (-z^2/4) * z^(-a+1/2) *
        (exp (-I*π*(a/2-1/4)) * parabolicCylinderU (-a) (I*z) +
      exp (I*π*(a/2-1/4)) * parabolicCylinderU (-a) (-I*z))) * hs

/-- Straight separating Barnes contour; exceptional-parameter deformations need residue
corrections. -/
@[dlmf 12.5.E9]
theorem parabolicCylinderV_barnes_integral {a z : ℂ} (_ha : ∀ n : ℕ, -1*a ≠ -n-1/2) (hz0 : z ≠ 0)
    (hz : |arg z| < π/4) {c : ℝ} (hc : 0 < c) (hca : 2*c < 1/2+-1*a.re) :
    HasIntegralWholeLine
      (fun y : ℝ => let t : ℂ := c+y*I; Gamma t*Gamma (1/2+-1*a-2*t)*2^t*z^(2*t)*cos (π*t))
      (2*π*Gamma (1/2+-1*a)*((Real.sqrt (π/2):ℂ)*exp (-z^2/4)*z^(-a+1/2))*parabolicCylinderV a z) :=
  parabolicCylinderV_barnes_integral' hz0 hz hc hca

end DLMF.Confluent
