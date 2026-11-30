/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Bessel.Asymptotics
public import DLMFMathlib.Analysis.ODE.Volterra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import DLMF.Hypergeometric.Basic.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.Confluent.Continuation
import DLMF.Confluent.Regularized
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMF.Confluent.Basic.KummerProperties
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Oscillator comparison for Kummer functions at large negative parameter

The substitution `u(s) = s^(c-1/2) exp(-s²/(8κ)) M(c/2-κ,c,s²/(4κ))`
gives a perturbed oscillator. Integral bounds compare it with the corresponding
Bessel solution for real parameters.

## Main results

* `hasDerivAt_largeAU'`.
* `tendsto_regularizedConfluent_sub_div`.
* `norm_largeAU_sub_largeAU0_le`.
-/

public noncomputable section

open Complex Filter Set DLMF.Hypergeometric
open scoped Real Nat Topology

namespace DLMF.Confluent

/-! ### A Tannery limit -/

/-- `(d - κ)_n / κⁿ → (-1)ⁿ` as `κ → +∞`. -/
theorem tendsto_pochhammer_sub_div_pow (d : ℝ) (n : ℕ) :
    Tendsto (fun κ : ℝ => pochhammer ((d - κ : ℝ) : ℂ) n / (κ : ℂ) ^ n) atTop
      (𝓝 ((-1 : ℂ) ^ n)) := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    have h1 : Tendsto (fun κ : ℝ => (((d - κ : ℝ) : ℂ) + n) / κ) atTop (𝓝 (-1)) := by
      have hr : Tendsto (fun κ : ℝ => (d + n) / κ - 1) atTop (𝓝 (0 - 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).sub_const 1
      have hc := (continuous_ofReal.tendsto _).comp hr
      rw [zero_sub, ofReal_neg, ofReal_one] at hc
      refine hc.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
      have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
      simp only [Function.comp_apply]
      push_cast
      field_simp
      ring
    have := ih.mul h1
    rw [show (-1 : ℂ) ^ n * -1 = (-1) ^ (n + 1) by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
    have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    rw [pochhammer_succ, pow_succ]
    field_simp

/-- The bound `‖(d - κ)_n / κⁿ‖ ≤ (1 + |d|)_n` for `κ ≥ 1`. -/
theorem norm_pochhammer_sub_div_pow_le (d : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) (n : ℕ) :
    ‖pochhammer ((d - κ : ℝ) : ℂ) n / (κ : ℂ) ^ n‖ ≤ (ascPochhammer ℝ n).eval (1 + |d|) := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    have hκ0 : 0 < κ := by linarith
    have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
    have hsplit : pochhammer ((d - κ : ℝ) : ℂ) (n + 1) / (κ : ℂ) ^ (n + 1) =
        pochhammer ((d - κ : ℝ) : ℂ) n / (κ : ℂ) ^ n * ((((d - κ : ℝ) : ℂ) + n) / κ) := by
      rw [pochhammer_succ, pow_succ]
      field_simp
    have hfac : ‖(((d - κ : ℝ) : ℂ) + n) / κ‖ ≤ 1 + |d| + n := by
      rw [show (((d - κ : ℝ) : ℂ) + n) / κ = (((d - κ + n) / κ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hκ0,
        div_le_iff₀ hκ0]
      have h1 : |d - κ + n| ≤ |d| + κ + n := by
        have := abs_add_le (d + n) (-κ)
        rw [show d + n + -κ = d - κ + n by ring, abs_neg, abs_of_pos hκ0] at this
        have h2 : |d + n| ≤ |d| + n := by
          have := abs_add_le d (n : ℝ)
          rwa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at this
        linarith
      have hdn : 0 ≤ |d| + n := by positivity
      nlinarith
    rw [hsplit, norm_mul, ascPochhammer_succ_eval]
    have hpos : 0 ≤ (ascPochhammer ℝ n).eval (1 + |d|) :=
      (ascPochhammer_pos n _ (by positivity)).le
    exact mul_le_mul ih (by simpa [add_assoc] using hfac) (norm_nonneg _) hpos

/-- **Tannery limit**: `𝐌(d - κ, b, w/κ) → ₀F̃₁(;b;-w)` as `κ → +∞`. -/
theorem tendsto_regularizedConfluent_sub_div (d : ℝ) (b w : ℂ) :
    Tendsto (fun κ : ℝ => regularizedHGFun {((d - κ : ℝ) : ℂ)} {b} (w / κ)) atTop
      (𝓝 (regularizedHGFun (∅ : Multiset ℂ) {b} (-w))) := by
  set T : ℕ → ℂ := fun n => w ^ n / n ! * (Gamma (b + n))⁻¹ with hT
  have hL : ∀ κ : ℝ, κ ≠ 0 → regularizedHGFun {((d - κ : ℝ) : ℂ)} {b} (w / κ) =
      ∑' n : ℕ, pochhammer ((d - κ : ℝ) : ℂ) n / (κ : ℂ) ^ n * T n := by
    intro κ hκ
    have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    rw [regularizedConfluent_eq_tsum]
    refine tsum_congr fun n => ?_
    simp only [hT, div_pow]
    field_simp
  have hR : regularizedHGFun (∅ : Multiset ℂ) {b} (-w) = ∑' n : ℕ, (-1 : ℂ) ^ n * T n := by
    rw [regularizedHGFun_eq_tsum]
    refine tsum_congr fun n => ?_
    rw [DLMF.Bessel.regularizedHGFunCoeff_empty, hT, neg_pow]
    field_simp
  rw [hR]
  have hsum : Summable fun n : ℕ => (ascPochhammer ℝ n).eval (1 + |d|) * ‖T n‖ := by
    have hs := summable_norm_iff.mpr
      (summable_regularizedConfluent_term (((1 + |d| : ℝ)) : ℂ) b (‖w‖ : ℂ))
    refine hs.congr fun n => ?_
    rw [pochhammer_ofReal]
    simp only [hT, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_inv, Complex.norm_natCast, abs_norm]
    rw [abs_of_nonneg ((ascPochhammer_pos n _ (by positivity)).le)]
    ring
  refine (tendsto_tsum_of_dominated_convergence hsum
    (fun n => (tendsto_pochhammer_sub_div_pow d n).mul_const (T n)) ?_).congr' ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_pochhammer_sub_div_pow_le d hκ n) (norm_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
    exact (hL κ hκ.ne').symm

/-! ### The Liouville normal form -/

/-- Chain rule for a complex function of a real-valued real function. -/
theorem hasDerivAt_comp_ofReal_real {F : ℂ → ℂ} {F' : ℂ} {m : ℝ → ℝ} {m' s : ℝ}
    (hF : HasDerivAt F F' (m s : ℂ)) (hm : HasDerivAt m m' s) :
    HasDerivAt (fun t : ℝ => F (m t : ℂ)) (F' * m') s := by
  have := hF.comp_ofReal.scomp s hm
  rw [real_smul, mul_comm] at this
  exact this

/-- `d/ds (s²/(4κ)) = s/(2κ)`. -/
theorem hasDerivAt_sq_div (κ s : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 / (4 * κ)) (s / (2 * κ)) s := by
  convert (hasDerivAt_pow 2 s).div_const (4 * κ) using 1
  norm_num
  ring

/-- `d/ds 𝐌(p, q, s²/(4κ)) = p 𝐌(p+1, q+1, s²/(4κ)) · s/(2κ)`. -/
theorem hasDerivAt_regularizedConfluent_sq_div (p q : ℂ) (κ s : ℝ) :
    HasDerivAt (fun t : ℝ => regularizedHGFun {p} {q} ((t ^ 2 / (4 * κ) : ℝ) : ℂ))
      (p * regularizedHGFun {p + 1} {q + 1} ((s ^ 2 / (4 * κ) : ℝ) : ℂ) *
        ((s / (2 * κ) : ℝ) : ℂ)) s := by
  have hF : HasDerivAt (regularizedHGFun {p} {q})
      (p * regularizedHGFun {p + 1} {q + 1} ((s ^ 2 / (4 * κ) : ℝ) : ℂ))
      ((s ^ 2 / (4 * κ) : ℝ) : ℂ) := by
    rw [← deriv_regularizedConfluent]
    exact (differentiableAt_regularizedConfluent p q _).hasDerivAt
  exact hasDerivAt_comp_ofReal_real (m := fun t : ℝ => t ^ 2 / (4 * κ)) hF
    (hasDerivAt_sq_div κ s)

/-- The parameter `a = c/2 - κ`. -/
@[expose]
def largeAParam (c κ : ℝ) : ℂ := ((c / 2 - κ : ℝ) : ℂ)

/-- `W(s) = 𝐌(c/2 - κ, c, s²/(4κ))`. -/
@[expose]
def largeAW (c κ s : ℝ) : ℂ :=
  regularizedHGFun {largeAParam c κ} {(c : ℂ)} ((s ^ 2 / (4 * κ) : ℝ) : ℂ)

/-- The derivative of `largeAW`. -/
@[expose]
def largeAW1 (c κ s : ℝ) : ℂ :=
  largeAParam c κ * regularizedHGFun {largeAParam c κ + 1} {(c : ℂ) + 1}
    ((s ^ 2 / (4 * κ) : ℝ) : ℂ) * ((s / (2 * κ) : ℝ) : ℂ)

/-- The gauge factor `s^{c-1/2} e^{-s²/(8κ)}`. -/
@[expose]
def largeAP (c κ s : ℝ) : ℝ := s ^ (c - 1 / 2) * Real.exp (-(s ^ 2 / (8 * κ)))

/-- The logarithmic derivative of the gauge factor. -/
@[expose]
def largeAH (c κ s : ℝ) : ℝ := (c - 1 / 2) / s - s / (4 * κ)

/-- The Liouville form `u(s) = s^{c-1/2} e^{-s²/(8κ)} 𝐌(c/2 - κ, c, s²/(4κ))`. -/
@[expose]
def largeAU (c κ s : ℝ) : ℂ := (largeAP c κ s : ℂ) * largeAW c κ s

/-- The derivative of `largeAU`. -/
@[expose]
def largeAU' (c κ s : ℝ) : ℂ :=
  (largeAP c κ s : ℂ) * ((largeAH c κ s : ℂ) * largeAW c κ s + largeAW1 c κ s)

/-- The potential: `u'' + u = g u` with `g = ((c-1)² - 1/4)/s² + s²/(16κ²)`. -/
@[expose]
def largeAG (c κ s : ℝ) : ℝ := ((c - 1) ^ 2 - 1 / 4) / s ^ 2 + s ^ 2 / (16 * κ ^ 2)

/-- The derivative of `W(s) = M̃(c/2-κ, c, s²/(4κ))` is `largeAW1`. -/
theorem hasDerivAt_largeAW (c κ s : ℝ) : HasDerivAt (largeAW c κ) (largeAW1 c κ s) s :=
  hasDerivAt_regularizedConfluent_sq_div _ _ κ s

/-- The derivative of `largeAW1`, by the chain rule and the derivative formula for `M̃`. -/
theorem hasDerivAt_largeAW1 (c κ s : ℝ) :
    HasDerivAt (largeAW1 c κ)
      (largeAParam c κ * ((largeAParam c κ + 1) *
        regularizedHGFun {largeAParam c κ + 2} {(c : ℂ) + 2} ((s ^ 2 / (4 * κ) : ℝ) : ℂ) *
          ((s / (2 * κ) : ℝ) : ℂ) * ((s / (2 * κ) : ℝ) : ℂ) +
        regularizedHGFun {largeAParam c κ + 1} {(c : ℂ) + 1} ((s ^ 2 / (4 * κ) : ℝ) : ℂ) *
          ((1 / (2 * κ) : ℝ) : ℂ))) s := by
  have h1 := hasDerivAt_regularizedConfluent_sq_div (largeAParam c κ + 1) ((c : ℂ) + 1) κ s
  rw [show largeAParam c κ + 1 + 1 = largeAParam c κ + 2 by ring,
    show (c : ℂ) + 1 + 1 = c + 2 by ring] at h1
  have h2 : HasDerivAt (fun t : ℝ => ((t / (2 * κ) : ℝ) : ℂ)) ((1 / (2 * κ) : ℝ) : ℂ) s := by
    have := ((hasDerivAt_id s).div_const (2 * κ)).ofReal_comp
    simpa using this
  have := (h1.mul h2).const_mul (largeAParam c κ)
  convert this using 1
  · funext t
    simp only [largeAW1, Pi.mul_apply]
    ring

/-- For `s > 0`, the gauge factor `P = s^{c-1/2} e^{-s²/(8κ)}` satisfies `P' = P H` with `H =
largeAH`. -/
theorem hasDerivAt_largeAP (c κ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (largeAP c κ) (largeAP c κ s * largeAH c κ s) s := by
  have h1 := Real.hasDerivAt_rpow_const (x := s) (p := c - 1 / 2) (Or.inl hs.ne')
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / (8 * κ))))
      (Real.exp (-(s ^ 2 / (8 * κ))) * -(s / (4 * κ))) s := by
    convert ((hasDerivAt_pow 2 s).div_const (8 * κ)).neg.exp using 1
    norm_num
    ring
  refine (h1.mul h2).congr_deriv ?_
  simp only [largeAP, largeAH]
  rw [Real.rpow_sub_one hs.ne']
  field_simp
  ring

/-- For `s > 0`, the Liouville form `u = P W` has derivative `largeAU'`. -/
theorem hasDerivAt_largeAU (c κ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (largeAU c κ) (largeAU' c κ s) s := by
  have hP := (hasDerivAt_largeAP c κ hs).ofReal_comp
  refine (hP.mul (hasDerivAt_largeAW c κ s)).congr_deriv ?_
  simp only [largeAU']
  push_cast
  ring

/-- For `s > 0`, `H'(s) = -(c-1/2)/s² - 1/(4κ)`. -/
theorem hasDerivAt_largeAH (c κ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (largeAH c κ) (-(c - 1 / 2) / s ^ 2 - 1 / (4 * κ)) s := by
  have h1 : HasDerivAt (fun t : ℝ => (c - 1 / 2) / t) ((c - 1 / 2) * -(s ^ 2)⁻¹) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hs.ne').const_mul (c - 1 / 2)
  have h2 : HasDerivAt (fun t : ℝ => t / (4 * κ)) (1 / (4 * κ)) s := by
    simpa using (hasDerivAt_id s).div_const (4 * κ)
  refine (h1.sub h2).congr_deriv ?_
  ring

/-- The Liouville normal form of Kummer's equation: `u'' = (g - 1) u`. -/
theorem hasDerivAt_largeAU' (c : ℝ) {κ : ℝ} (hκ : 0 < κ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (largeAU' c κ) ((largeAG c κ s - 1) • largeAU c κ s) s := by
  have hP := (hasDerivAt_largeAP c κ hs).ofReal_comp
  have hH := (hasDerivAt_largeAH c κ hs).ofReal_comp
  have hW := hasDerivAt_largeAW c κ s
  have hW1 := hasDerivAt_largeAW1 c κ s
  refine (hP.mul ((hH.mul hW).add hW1)).congr_deriv ?_
  have hcont := regularizedConfluent_ode_contiguous (largeAParam c κ) (c : ℂ)
    ((s ^ 2 / (4 * κ) : ℝ) : ℂ)
  simp only [Pi.add_apply, Pi.mul_apply, largeAU, largeAW, largeAW1, largeAParam] at hcont ⊢
  set aR : ℝ := c / 2 - κ with haR
  set z : ℝ := s ^ 2 / (4 * κ) with hz
  set σ : ℝ := s / (2 * κ) with hσ
  set q : ℝ := 1 / (2 * κ) with hq
  set h : ℝ := largeAH c κ s with hh
  set G : ℝ := largeAG c κ s with hG
  set M0 := regularizedHGFun {(aR : ℂ)} {(c : ℂ)} (z : ℂ)
  set M1 := regularizedHGFun {(aR : ℂ) + 1} {(c : ℂ) + 1} (z : ℂ)
  set M2 := regularizedHGFun {(aR : ℂ) + 2} {(c : ℂ) + 2} (z : ℂ)
  have e0 : h ^ 2 + (-(c - 1 / 2) / s ^ 2 - 1 / (4 * κ)) - (G - 1) = -aR / κ := by
    simp only [hh, hG, haR, largeAH, largeAG]
    field_simp
    ring
  have e1 : 2 * h * σ + q = (c - z) / κ := by
    simp only [hh, hσ, hq, hz, largeAH]
    field_simp
    ring
  have e2 : σ * σ = z / κ := by
    simp only [hσ, hz]
    field_simp
    ring
  have e0c : (h : ℂ) ^ 2 + (((-(c - 1 / 2) / s ^ 2 - 1 / (4 * κ) : ℝ)) : ℂ) - ((G : ℂ) - 1) =
      -(aR : ℂ) / κ := by exact_mod_cast e0
  have e1c : 2 * (h : ℂ) * σ + q = ((c : ℂ) - z) / κ := by exact_mod_cast e1
  have e2c : (σ : ℂ) * σ = z / κ := by exact_mod_cast e2
  have hP' : ((largeAP c κ s * h : ℝ) : ℂ) = (largeAP c κ s : ℂ) * h := by push_cast; ring
  rw [hP', real_smul, ofReal_sub G 1, ofReal_one]
  linear_combination (largeAP c κ s : ℂ) * M0 * e0c + (largeAP c κ s : ℂ) * aR * M1 * e1c +
    (largeAP c κ s : ℂ) * aR * (aR + 1) * M2 * e2c +
    (largeAP c κ s : ℂ) * (aR / κ) * hcont

/-! ### The Bessel limit equation -/

/-- `V(s) = ₀F̃₁(;c;-s²/4)`. -/
@[expose]
def largeAV (c s : ℝ) : ℂ := regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} ((-(s ^ 2 / 4) : ℝ) : ℂ)

/-- The derivative of `largeAV`. -/
@[expose]
def largeAV1 (c s : ℝ) : ℂ :=
  regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} ((-(s ^ 2 / 4) : ℝ) : ℂ) * ((-(s / 2) : ℝ) : ℂ)

/-- The gauge factor `s^{c-1/2}`. -/
@[expose]
def largeAQ (c s : ℝ) : ℝ := s ^ (c - 1 / 2)

/-- The logarithmic derivative of `largeAQ`. -/
@[expose]
def largeAH0 (c s : ℝ) : ℝ := (c - 1 / 2) / s

/-- The limit Liouville form `u₀(s) = s^{c-1/2} ₀F̃₁(;c;-s²/4) = 2^{c-1} √s J_{c-1}(s)`. -/
@[expose]
def largeAU0 (c s : ℝ) : ℂ := (largeAQ c s : ℂ) * largeAV c s

/-- The derivative of `largeAU0`. -/
@[expose]
def largeAU0' (c s : ℝ) : ℂ :=
  (largeAQ c s : ℂ) * ((largeAH0 c s : ℂ) * largeAV c s + largeAV1 c s)

/-- The limit potential `((c-1)² - 1/4)/s²`. -/
@[expose]
def largeAG0 (c s : ℝ) : ℝ := ((c - 1) ^ 2 - 1 / 4) / s ^ 2

/-- `d/ds (-s²/4) = -s/2`. -/
theorem hasDerivAt_neg_sq_div_four (s : ℝ) :
    HasDerivAt (fun t : ℝ => -(t ^ 2 / 4)) (-(s / 2)) s := by
  convert ((hasDerivAt_pow 2 s).div_const 4).neg using 1
  norm_num
  ring

/-- The derivative of `V(s) = ₀F̃₁(;c;-s²/4)` is `largeAV1`. -/
theorem hasDerivAt_largeAV (c s : ℝ) : HasDerivAt (largeAV c) (largeAV1 c s) s :=
  hasDerivAt_comp_ofReal_real (m := fun t : ℝ => -(t ^ 2 / 4))
    (DLMF.Bessel.hasDerivAt_regularized0F1 _ _) (hasDerivAt_neg_sq_div_four s)

/-- The derivative of `largeAV1`, by the chain rule for `₀F̃₁`. -/
theorem hasDerivAt_largeAV1 (c s : ℝ) :
    HasDerivAt (largeAV1 c)
      (regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1 + 1} ((-(s ^ 2 / 4) : ℝ) : ℂ) *
          ((-(s / 2) : ℝ) : ℂ) * ((-(s / 2) : ℝ) : ℂ) +
        regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} ((-(s ^ 2 / 4) : ℝ) : ℂ) *
          ((-(1 / 2) : ℝ) : ℂ)) s := by
  have h1 := hasDerivAt_comp_ofReal_real (m := fun t : ℝ => -(t ^ 2 / 4))
    (DLMF.Bessel.hasDerivAt_regularized0F1 ((c : ℂ) + 1) _) (hasDerivAt_neg_sq_div_four s)
  have h2 : HasDerivAt (fun t : ℝ => ((-(t / 2) : ℝ) : ℂ)) ((-(1 / 2) : ℝ) : ℂ) s := by
    have := ((hasDerivAt_id s).div_const 2).neg.ofReal_comp
    simpa using this
  exact h1.mul h2

/-- For `s > 0`, `Q = s^{c-1/2}` satisfies `Q' = Q H₀` with `H₀ = (c-1/2)/s`. -/
theorem hasDerivAt_largeAQ (c : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (largeAQ c) (largeAQ c s * largeAH0 c s) s := by
  refine (Real.hasDerivAt_rpow_const (x := s) (p := c - 1 / 2) (Or.inl hs.ne')).congr_deriv ?_
  simp only [largeAQ, largeAH0]
  rw [Real.rpow_sub_one hs.ne']
  field_simp

/-- For `s > 0`, the limit Liouville form `u₀ = Q V` has derivative `largeAU0'`. -/
theorem hasDerivAt_largeAU0 (c : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (largeAU0 c) (largeAU0' c s) s := by
  have hP := (hasDerivAt_largeAQ c hs).ofReal_comp
  refine (hP.mul (hasDerivAt_largeAV c s)).congr_deriv ?_
  simp only [largeAU0']
  push_cast
  ring

/-- For `s > 0`, `H₀'(s) = -(c-1/2)/s²`. -/
theorem hasDerivAt_largeAH0 (c : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (largeAH0 c) (-(c - 1 / 2) / s ^ 2) s := by
  have h1 : HasDerivAt (fun t : ℝ => (c - 1 / 2) / t) ((c - 1 / 2) * -(s ^ 2)⁻¹) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hs.ne').const_mul (c - 1 / 2)
  refine h1.congr_deriv ?_
  ring

/-- The Liouville form of Bessel's equation: `u₀'' = (g₀ - 1) u₀`. -/
theorem hasDerivAt_largeAU0' (c : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (largeAU0' c) ((largeAG0 c s - 1) • largeAU0 c s) s := by
  have hP := (hasDerivAt_largeAQ c hs).ofReal_comp
  have hH := (hasDerivAt_largeAH0 c hs).ofReal_comp
  refine (hP.mul ((hH.mul (hasDerivAt_largeAV c s)).add
    (hasDerivAt_largeAV1 c s))).congr_deriv ?_
  have hcont := DLMF.Bessel.regularized0F1_contiguous (c : ℂ) ((-(s ^ 2 / 4) : ℝ) : ℂ)
  simp only [Pi.add_apply, Pi.mul_apply, largeAU0, largeAV, largeAV1] at hcont ⊢
  set w : ℝ := -(s ^ 2 / 4) with hw
  set σ : ℝ := -(s / 2) with hσ
  set h : ℝ := largeAH0 c s with hh
  set G : ℝ := largeAG0 c s with hG
  set F0 := regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} (w : ℂ)
  set F1 := regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} (w : ℂ)
  set F2 := regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1 + 1} (w : ℂ)
  have e0 : h ^ 2 + (-(c - 1 / 2) / s ^ 2) - (G - 1) = 1 := by
    simp only [hh, hG, largeAH0, largeAG0]
    field_simp
    ring
  have e1 : 2 * h * σ + (-(1 / 2)) = -c := by
    simp only [hh, hσ, largeAH0]
    field_simp
    ring
  have e2 : σ * σ = -w := by
    simp only [hσ, hw]
    ring
  have e0c : (h : ℂ) ^ 2 + ((-(c - 1 / 2) / s ^ 2 : ℝ) : ℂ) - ((G : ℂ) - 1) = 1 := by
    exact_mod_cast e0
  have e1c : 2 * (h : ℂ) * σ + ((-(1 / 2) : ℝ) : ℂ) = -c := by exact_mod_cast e1
  have e2c : (σ : ℂ) * σ = -w := by exact_mod_cast e2
  have hP' : ((largeAQ c s * h : ℝ) : ℂ) = (largeAQ c s : ℂ) * h := by push_cast; ring
  rw [hP', real_smul, ofReal_sub G 1, ofReal_one]
  linear_combination (largeAQ c s : ℂ) * F0 * e0c + (largeAQ c s : ℂ) * F1 * e1c +
    (largeAQ c s : ℂ) * F2 * e2c + (largeAQ c s : ℂ) * hcont

/-! ### Convergence of the data at a fixed point -/

/-- `b/κ → 0` as `κ → ∞`. -/
theorem tendsto_div_atTop_zero (b : ℝ) : Tendsto (fun κ : ℝ => b / κ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-- As `κ → ∞`, `M̃(c/2-κ, c, s²/(4κ)) → ₀F̃₁(;c;-s²/4)`. -/
theorem tendsto_largeAW (c s : ℝ) :
    Tendsto (fun κ : ℝ => largeAW c κ s) atTop (𝓝 (largeAV c s)) := by
  have h := tendsto_regularizedConfluent_sub_div (c / 2) (c : ℂ) ((s ^ 2 / 4 : ℝ) : ℂ)
  have hV : largeAV c s = regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} (-((s ^ 2 / 4 : ℝ) : ℂ)) := by
    simp only [largeAV]
    push_cast
    ring_nf
  rw [hV]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  simp only [largeAW, largeAParam]
  congr 2
  push_cast
  field_simp

/-- As `κ → ∞`, the derivative `largeAW1` tends to `largeAV1`. -/
theorem tendsto_largeAW1 (c s : ℝ) :
    Tendsto (fun κ : ℝ => largeAW1 c κ s) atTop (𝓝 (largeAV1 c s)) := by
  have h := tendsto_regularizedConfluent_sub_div (c / 2 + 1) ((c : ℂ) + 1) ((s ^ 2 / 4 : ℝ) : ℂ)
  have ha : Tendsto (fun κ : ℝ => (((c / 2) / κ - 1 : ℝ) : ℂ)) atTop (𝓝 ((0 - 1 : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp ((tendsto_div_atTop_zero (c / 2)).sub_const 1)
  have := (ha.mul h).mul_const ((s / 2 : ℝ) : ℂ)
  have hV : largeAV1 c s = ((0 - 1 : ℝ) : ℂ) *
      regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} (-((s ^ 2 / 4 : ℝ) : ℂ)) *
        ((s / 2 : ℝ) : ℂ) := by
    simp only [largeAV1]
    push_cast
    ring_nf
  rw [hV]
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  simp only [largeAW1, largeAParam]
  have harg : (((s ^ 2 / 4 : ℝ) : ℂ) / κ) = ((s ^ 2 / (4 * κ) : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hpar : (((c / 2 + 1 - κ : ℝ)) : ℂ) = ((c / 2 - κ : ℝ) : ℂ) + 1 := by push_cast; ring
  rw [harg, hpar]
  push_cast
  field_simp

/-- As `κ → ∞`, the gauge factor `s^{c-1/2} e^{-s²/(8κ)}` tends to `s^{c-1/2}`. -/
theorem tendsto_largeAP (c s : ℝ) :
    Tendsto (fun κ : ℝ => largeAP c κ s) atTop (𝓝 (largeAQ c s)) := by
  have h : Tendsto (fun κ : ℝ => Real.exp (-(s ^ 2 / 8 / κ))) atTop (𝓝 (Real.exp (-0))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_div_atTop_zero _).neg
  rw [neg_zero, Real.exp_zero] at h
  have := h.const_mul (s ^ (c - 1 / 2))
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards with κ
  simp only [largeAP]
  congr 3
  ring

/-- As `κ → ∞`, `largeAH` tends to `largeAH0`. -/
theorem tendsto_largeAH (c s : ℝ) :
    Tendsto (fun κ : ℝ => largeAH c κ s) atTop (𝓝 (largeAH0 c s)) := by
  have := (tendsto_div_atTop_zero (s / 4)).const_sub ((c - 1 / 2) / s)
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards with κ
  simp only [largeAH]
  ring

/-- As `κ → ∞`, the Liouville form `u` tends to `u₀`. -/
theorem tendsto_largeAU (c s : ℝ) :
    Tendsto (fun κ : ℝ => largeAU c κ s) atTop (𝓝 (largeAU0 c s)) :=
  ((continuous_ofReal.tendsto _).comp (tendsto_largeAP c s)).mul (tendsto_largeAW c s)

/-- As `κ → ∞`, the derivative `u'` tends to `u₀'`. -/
theorem tendsto_largeAU' (c s : ℝ) :
    Tendsto (fun κ : ℝ => largeAU' c κ s) atTop (𝓝 (largeAU0' c s)) :=
  ((continuous_ofReal.tendsto _).comp (tendsto_largeAP c s)).mul
    ((((continuous_ofReal.tendsto _).comp (tendsto_largeAH c s)).mul
      (tendsto_largeAW c s)).add (tendsto_largeAW1 c s))

/-! ### The limit in terms of Bessel functions -/

/-- `J_μ(s) = (s/2)^μ ₀F̃₁(;μ+1;-s²/4)` for real `s > 0` and real `μ`. -/
theorem besselJ_ofReal_eq (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    besselJ (μ : ℂ) (s : ℂ) = (((s / 2) ^ μ : ℝ) : ℂ) *
      regularizedHGFun (∅ : Multiset ℂ) {(μ : ℂ) + 1} ((-(s ^ 2 / 4) : ℝ) : ℂ) := by
  rw [DLMF.Bessel.besselJ_eq_regularized, ofReal_cpow (by positivity)]
  push_cast
  ring_nf

/-- For `s > 0`, `2^{c-1} √s (s/2)^{c-1} = s^{c-1/2}`. -/
theorem rpow_identity {c s : ℝ} (hs : 0 < s) :
    (2 : ℝ) ^ (c - 1) * Real.sqrt s * (s / 2) ^ (c - 1) = s ^ (c - 1 / 2) := by
  have h2 : (0 : ℝ) < 2 ^ (c - 1) := by positivity
  rw [Real.div_rpow hs.le (by norm_num), Real.sqrt_eq_rpow,
    show c - 1 / 2 = 1 / 2 + (c - 1) by ring, Real.rpow_add hs]
  field_simp

/-- For `s > 0`, `2^{c-1} √s (s/2)^c = s^{c-1/2} (s/2)`. -/
theorem rpow_identity' {c s : ℝ} (hs : 0 < s) :
    (2 : ℝ) ^ (c - 1) * Real.sqrt s * (s / 2) ^ c = s ^ (c - 1 / 2) * (s / 2) := by
  have h := rpow_identity (c := c) hs
  have e : (s / 2) ^ c = (s / 2) ^ (c - 1) * (s / 2) := by
    rw [Real.rpow_sub_one (by positivity)]
    field_simp
  rw [e, ← h]
  ring

/-- `u₀(s) = 2^{c-1} √s J_{c-1}(s)`. -/
theorem largeAU0_eq (c : ℝ) {s : ℝ} (hs : 0 < s) :
    largeAU0 c s = (((2 : ℝ) ^ (c - 1) : ℝ) : ℂ) *
      ((Real.sqrt s : ℝ) * besselJ ((c - 1 : ℝ) : ℂ) (s : ℂ)) := by
  rw [besselJ_ofReal_eq _ hs, largeAU0, largeAQ, largeAV, ← rpow_identity (c := c) hs]
  push_cast
  ring_nf

/-- `u₀'(s) = 2^{c-1} ((c - 1/2)/s · √s J_{c-1}(s) - √s J_c(s))`. -/
lemma largeAU0'_eq (c : ℝ) {s : ℝ} (hs : 0 < s) :
    largeAU0' c s = (((2 : ℝ) ^ (c - 1) : ℝ) : ℂ) *
      ((((c - 1 / 2) / s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) * besselJ ((c - 1 : ℝ) : ℂ) (s : ℂ)) -
        (Real.sqrt s : ℝ) * besselJ (c : ℂ) (s : ℂ)) := by
  have h1 := largeAU0_eq c hs
  rw [largeAU0] at h1
  rw [largeAU0', mul_add, ← mul_assoc, mul_comm (largeAQ c s : ℂ), mul_assoc, h1,
    besselJ_ofReal_eq c hs, largeAV1, largeAH0]
  have hq : (largeAQ c s : ℂ) * ((-(s / 2) : ℝ) : ℂ) =
      -((((2 : ℝ) ^ (c - 1) * Real.sqrt s * (s / 2) ^ c) : ℝ) : ℂ) := by
    rw [rpow_identity' hs, largeAQ]
    push_cast
    ring
  have hF : regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} ((-(s ^ 2 / 4) : ℝ) : ℂ) *
      ((largeAQ c s : ℂ) * ((-(s / 2) : ℝ) : ℂ)) = largeAQ c s *
        (regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ) + 1} ((-(s ^ 2 / 4) : ℝ) : ℂ) *
          ((-(s / 2) : ℝ) : ℂ)) := by ring
  rw [← hF, hq]
  push_cast
  ring

/-- `√s J_μ(s) = O(1)` as `s → +∞`, for real `μ`. -/
theorem sqrt_mul_besselJ_isBigO (μ : ℝ) :
    (fun s : ℝ => ((Real.sqrt s : ℝ) : ℂ) * besselJ (μ : ℂ) (s : ℂ)) =O[atTop]
      (fun _ => (1 : ℝ)) := by
  have hJ := DLMF.Bessel.besselJ_sub_cos_isBigO (μ : ℂ)
  have h0 : (fun s : ℝ => ((Real.sqrt s : ℝ) : ℂ)) =O[atTop] (fun s => Real.sqrt s) :=
    Asymptotics.IsBigO.of_bound 1 (by filter_upwards with s; simp)
  have h1 := h0.mul hJ
  have h2 : (fun s : ℝ => Real.sqrt s * s ^ (-(3 / 2) : ℝ)) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s := by linarith
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), norm_one, one_mul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_add hs0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)
  have h3 : (fun s : ℝ => ((Real.sqrt s : ℝ) : ℂ) *
      ((Real.sqrt (2 / (π * s)) : ℂ) * cos (s - (μ : ℂ) * π / 2 - π / 4))) =O[atTop]
      (fun _ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (Real.sqrt (2 / π)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [norm_one, mul_one, ← mul_assoc, norm_mul]
    have hc : cos ((s : ℂ) - (μ : ℂ) * π / 2 - π / 4) =
        ((Real.cos (s - μ * π / 2 - π / 4) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
    have hsq : ((Real.sqrt s : ℝ) : ℂ) * (Real.sqrt (2 / (π * s)) : ℂ) =
        ((Real.sqrt (2 / π) : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← Real.sqrt_mul hs.le]
      congr 2
      field_simp
    rw [hsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  have h4 := (h1.trans h2).add h3
  refine h4.congr_left fun s => ?_
  ring

/-! ### Matching on `[s₀, S]` -/

/-- `∫_a^b A/t² dt = A/a - A/b` for `0 < a ≤ b`. -/
theorem integral_recip_sq_eq (A : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, A / t ^ 2 = A / a - A / b := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun t : ℝ => -(A / t)) (A / t ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    have := ((hasDerivAt_inv ht0).const_mul A).neg
    convert this using 1
    · funext y
      simp [div_eq_mul_inv]
    · field_simp
  have hcont : ContinuousOn (fun t : ℝ => A / t ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine continuousOn_const.div (continuousOn_pow 2) fun t ht => ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  ring

/-- The potential `g = ((c-1)² - 1/4)/s² + s²/(16κ²)` is continuous on `[a, b]` for `a > 0`. -/
theorem continuousOn_largeAG (c κ : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (largeAG c κ) (Icc a b) := by
  refine ContinuousOn.add (continuousOn_const.div (continuousOn_pow 2) fun t ht => ?_)
    (by fun_prop)
  exact pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne'

/-- The limit potential `((c-1)² - 1/4)/s²` is continuous on `[a, b]` for `a > 0`. -/
theorem continuousOn_largeAG0 (c : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (largeAG0 c) (Icc a b) :=
  continuousOn_const.div (continuousOn_pow 2) fun _t ht =>
    pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne'

/-- For `κ > 0` and `0 < a ≤ b`, `∫_a^b |g| ≤ |(c-1)² - 1/4|/a + b³/(16κ²)`. -/
theorem integral_abs_largeAG_le (c : ℝ) {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, |largeAG c κ t| ≤ |(c - 1) ^ 2 - 1 / 4| / a + b ^ 3 / (16 * κ ^ 2) := by
  set A := |(c - 1) ^ 2 - 1 / 4|
  have hle : ∫ t in a..b, |largeAG c κ t| ≤
      ∫ t in a..b, (A / t ^ 2 + b ^ 2 / (16 * κ ^ 2)) := by
    refine intervalIntegral.integral_mono_on hab
      ((continuousOn_largeAG c κ ha).abs.intervalIntegrable_of_Icc hab) ?_ ?_
    · refine (ContinuousOn.add (continuousOn_const.div (continuousOn_pow 2) fun t ht => ?_)
        continuousOn_const).intervalIntegrable_of_Icc hab
      exact pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne'
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
      simp only [largeAG]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
      · rw [abs_of_nonneg (by positivity)]
        gcongr
        exact ht.2
  have hint : ∫ t in a..b, (A / t ^ 2 + b ^ 2 / (16 * κ ^ 2)) =
      (A / a - A / b) + (b - a) * (b ^ 2 / (16 * κ ^ 2)) := by
    rw [intervalIntegral.integral_add, integral_recip_sq_eq A ha hab,
      intervalIntegral.integral_const, smul_eq_mul]
    · refine (continuousOn_const.div (continuousOn_pow 2) fun t ht => ?_).intervalIntegrable
      rw [uIcc_of_le hab] at ht
      exact pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne'
    · exact intervalIntegrable_const
  rw [hint] at hle
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : 0 ≤ A / b := by positivity
  have h2 : (b - a) * (b ^ 2 / (16 * κ ^ 2)) ≤ b ^ 3 / (16 * κ ^ 2) := by
    rw [show b ^ 3 / (16 * κ ^ 2) = b * (b ^ 2 / (16 * κ ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- For `0 < a ≤ b`, `∫_a^b |g₀| ≤ |(c-1)² - 1/4|/a`. -/
theorem integral_abs_largeAG0_le (c : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, |largeAG0 c t| ≤ |(c - 1) ^ 2 - 1 / 4| / a := by
  have heq : ∀ t ∈ Icc a b, |largeAG0 c t| = |(c - 1) ^ 2 - 1 / 4| / t ^ 2 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    rw [largeAG0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
  rw [intervalIntegral.integral_congr (g := fun t => |(c - 1) ^ 2 - 1 / 4| / t ^ 2)
    (by rw [uIcc_of_le hab]; exact heq), integral_recip_sq_eq _ ha hab]
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have : 0 ≤ |(c - 1) ^ 2 - 1 / 4| / b := by positivity
  linarith

/-- The free oscillator solution is linear in its coefficients: `oscFree(c,d) - oscFree(c',d') =
oscFree(c-c', d-d')`. -/
theorem oscFree_sub (ω a : ℝ) (c d c' d' : ℂ) (x : ℝ) :
    ODE.oscFree ω a c d x - ODE.oscFree ω a c' d' x = ODE.oscFree ω a (c - c') (d - d') x := by
  simp only [ODE.oscFree, smul_sub]
  abel

/-- The matching estimate on `[s₀, S]`, from the Volterra perturbation bound. -/
theorem norm_largeAU_sub_largeAU0_le (c : ℝ) {κ s₀ S : ℝ} (hκ : 0 < κ) (hs₀ : 0 < s₀)
    (hS : s₀ ≤ S) :
    ‖largeAU c κ S - largeAU0 c S‖ ≤
      (‖largeAU c κ s₀‖ + ‖largeAU' c κ s₀‖) *
          (Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀ + S ^ 3 / (16 * κ ^ 2)) - 1) +
        (‖largeAU c κ s₀ - largeAU0 c s₀‖ + ‖largeAU' c κ s₀ - largeAU0' c s₀‖) +
        (‖largeAU0 c s₀‖ + ‖largeAU0' c s₀‖) *
          (Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀) - 1) := by
  have hpos : ∀ t ∈ Icc s₀ S, 0 < t := fun t ht => lt_of_lt_of_le hs₀ ht.1
  have hSmem : S ∈ Icc s₀ S := ⟨hS, le_rfl⟩
  have h1 := ODE.norm_sub_oscFree_le' (E := ℂ) (ω := 1) one_ne_zero
    (continuousOn_largeAG c κ hs₀) (fun t ht => hasDerivAt_largeAU c κ (hpos t ht))
    (fun t ht => by simpa using hasDerivAt_largeAU' c hκ (hpos t ht)) hSmem
  have h0 := ODE.norm_sub_oscFree_le' (E := ℂ) (ω := 1) one_ne_zero
    (continuousOn_largeAG0 c hs₀) (fun t ht => hasDerivAt_largeAU0 c (hpos t ht))
    (fun t ht => by simpa using hasDerivAt_largeAU0' c (hpos t ht)) hSmem
  simp only [abs_one, div_one] at h1 h0
  have hI := integral_abs_largeAG_le c hκ hs₀ hS
  have hI0 := integral_abs_largeAG0_le c hs₀ hS
  have hosc := ODE.norm_oscFree_le 1 s₀ (largeAU c κ s₀ - largeAU0 c s₀)
    (largeAU' c κ s₀ - largeAU0' c s₀) S
  simp only [abs_one, div_one] at hosc
  rw [← oscFree_sub] at hosc
  have hD : largeAU c κ S - largeAU0 c S =
      (largeAU c κ S - ODE.oscFree 1 s₀ (largeAU c κ s₀) (largeAU' c κ s₀) S) +
        (ODE.oscFree 1 s₀ (largeAU c κ s₀) (largeAU' c κ s₀) S -
          ODE.oscFree 1 s₀ (largeAU0 c s₀) (largeAU0' c s₀) S) -
        (largeAU0 c S - ODE.oscFree 1 s₀ (largeAU0 c s₀) (largeAU0' c s₀) S) := by abel
  rw [hD]
  have he1 : Real.exp (∫ t in s₀..S, |largeAG c κ t|) - 1 ≤
      Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀ + S ^ 3 / (16 * κ ^ 2)) - 1 := by
    gcongr
  have he0 : Real.exp (∫ t in s₀..S, |largeAG0 c t|) - 1 ≤
      Real.exp (|(c - 1) ^ 2 - 1 / 4| / s₀) - 1 := by
    gcongr
  have hn1 : 0 ≤ ‖largeAU c κ s₀‖ + ‖largeAU' c κ s₀‖ := by positivity
  have hn0 : 0 ≤ ‖largeAU0 c s₀‖ + ‖largeAU0' c s₀‖ := by positivity
  calc _ ≤ ‖largeAU c κ S - ODE.oscFree 1 s₀ (largeAU c κ s₀) (largeAU' c κ s₀) S‖ +
        ‖ODE.oscFree 1 s₀ (largeAU c κ s₀) (largeAU' c κ s₀) S -
          ODE.oscFree 1 s₀ (largeAU0 c s₀) (largeAU0' c s₀) S‖ +
        ‖largeAU0 c S - ODE.oscFree 1 s₀ (largeAU0 c s₀) (largeAU0' c s₀) S‖ :=
        norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ _ := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_left he1 hn1)
        · exact h0.trans (mul_le_mul_of_nonneg_left he0 hn0)

/-! ### The limit -/

end DLMF.Confluent
