/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.IntegralRepresentations.Oscillatory
public import DLMF.Airy.Asymptotics.LaplaceSectors
import DLMF.Airy.Scorer.Expansions
import DLMF.Airy.Bessel
import DLMF.Airy.StieltjesForm
import DLMF.Airy.Relations.InverseBesselRelations
import DLMF.Bessel.KIntegralRep
import Carlson.Elliptic.Addition
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Bessel.Basic.SecondKind
import DLMF.Airy.Basic.Properties

/-!
# Integral representations of Airy functions: Gaussian, cubic and Laplace forms (DLMF §9.5)

The cubic and Gaussian integrals and the Laplace-type integral for `Ai`. The contour integrals
and the oscillatory integrals 9.5.1–9.5.3 are in `DLMF.Airy.IntegralRepresentations.Oscillatory`.

## Main definitions

* `IntegralRepresentation.sector`: the open sector `|arg z| < α`.

## Main results

* `airyAi_cubic_integral`: DLMF 9.5.6.
* `airyAi_gaussian_cos_integral`: DLMF 9.5.7.
* `airyAi_laplace_integral`: DLMF 9.5.8.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent
open scoped Real Topology
open DLMF.Core

namespace DLMF.Airy

/-! ### The Gaussian form 9.5.7

For `x > 0` the line `Im v = 0` of 9.5.1 is shifted to `Im v = √x` (Cauchy's theorem on a
rectangle, through a primitive); the result extends to the slit plane by the identity theorem.
-/
/-- Integral of an entire function along a line `r ↦ p + r c`, via a primitive. -/
theorem IntegralRepresentation.integral_line {f g : ℂ → ℂ} (hg : ∀ w, HasDerivAt g (f w) w)
    (hf : Continuous f) (p c : ℂ) (a b : ℝ) :
    ∫ r in a..b, c * f (p + r * c) = g (p + b * c) - g (p + a * c) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => g (p + r * c)) (c * f (p + r * c)) r := by
    intro r
    have h := (hg (p + (r : ℂ) * c)).comp (r : ℂ)
      (((hasDerivAt_id (r : ℂ)).mul_const c).const_add p)
    simp only [Function.comp_def, id, one_mul] at h
    rw [mul_comm]
    exact h.comp_ofReal (e := fun w => g (p + w * c))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (u := fun r : ℝ => c * f (p + r * c)) (by fun_prop) _ _)

/-- Norm of the oscillatory integrand on a vertical segment. -/
theorem IntegralRepresentation.norm_oscillatory_vertical (x s b : ℝ) :
    ‖I * IntegralRepresentation.oscillatory x (s + b * I)‖ =
        Real.exp (-(s ^ 2 * b) + b ^ 3 / 3 - x * b) := by
  rw [norm_mul, norm_I, one_mul, IntegralRepresentation.oscillatory, norm_exp]
  congr 1
  simp only [mul_re, I_re, I_im, add_im, div_ofNat_im, mul_im, ofReal_re, ofReal_im, add_re,
    div_ofNat_re, zero_mul, one_mul, pow_succ, pow_zero, mul_one]
  ring

/-- Bound for the vertical sides of the rectangle `[-R, R] × [0, √x]`. -/
theorem IntegralRepresentation.vertical_bound {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) {s : ℝ}
    (hs : 1 ≤ s ^ 2) :
    ‖∫ b in (0 : ℝ)..c, I * IntegralRepresentation.oscillatory x (s + b * I)‖ ≤
        Real.exp (c ^ 3 / 3) / s ^ 2 := by
  have hs0 : 0 < s ^ 2 := by linarith
  calc _ ≤ ∫ b in (0 : ℝ)..c, Real.exp (c ^ 3 / 3) * Real.exp (-(s ^ 2 * b)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hc (Eventually.of_forall fun b hb => ?_)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [IntegralRepresentation.norm_oscillatory_vertical, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hb0 : 0 ≤ b := hb.1.le
        have : b ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ hb0 hb.2 3
        nlinarith [mul_nonneg hx hb0]
    _ = Real.exp (c ^ 3 / 3) * ∫ b in (0 : ℝ)..c, Real.exp (-(s ^ 2 * b)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ Real.exp (c ^ 3 / 3) * (1 / s ^ 2) := by
        gcongr; exact IntegralRepresentation.integral_exp_neg_le hs0 _
    _ = _ := by ring

/-- `osc(a) + osc(-a) = 2 cos(a³/3 + xa)` on the real axis. -/
theorem IntegralRepresentation.oscillatory_add_neg (x a : ℝ) :
    IntegralRepresentation.oscillatory x a + IntegralRepresentation.oscillatory x (-a : ℝ) = 2 *
        (Real.cos (a ^ 3 / 3 + x * a) : ℂ) := by
  rw [IntegralRepresentation.oscillatory_ofReal, IntegralRepresentation.oscillatory_ofReal,
      ofReal_cos, Complex.cos]
  push_cast; ring_nf

/-- The oscillatory integrand on the line `Im v = √x`. -/
theorem IntegralRepresentation.oscillatory_shift {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    IntegralRepresentation.oscillatory x (a + Real.sqrt x * I) =
        exp (-(2 / 3 * (Real.sqrt x : ℂ) ^ 3)) *
      (exp (-(Real.sqrt x : ℂ) * (a : ℂ) ^ 2) * exp ((a : ℂ) ^ 3 / 3 * I)) := by
  have hc : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = x := by rw [← ofReal_pow, Real.sq_sqrt hx]
  rw [IntegralRepresentation.oscillatory, ← exp_add, ← exp_add]
  congr 1
  rw [← hc]
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have h4 : I ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, I_sq]; ring
  ring_nf
  rw [I_sq, h3, h4]
  ring


/-- The Gaussian–cosine integrand is dominated by the Gaussian. -/
theorem IntegralRepresentation.norm_gauss_cos_le (s : ℂ) (t : ℝ) :
    ‖exp (-s * (t : ℂ) ^ 2) * cos ((t : ℂ) ^ 3 / 3)‖ ≤ Real.exp (-s.re * t ^ 2) := by
  rw [norm_mul, norm_exp, show (t : ℂ) ^ 3 / 3 = ((t ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cos, norm_real, Real.norm_eq_abs]
  have h1 := Real.abs_cos_le_one (t ^ 3 / 3)
  have h2 : (-s * (t : ℂ) ^ 2).re = -s.re * t ^ 2 := by
    rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal, neg_re]
  rw [h2]
  calc _ ≤ Real.exp (-s.re * t ^ 2) * 1 := by gcongr
    _ = _ := mul_one _

/-- Integrability of the Gaussian–cosine integrand for `Re s > 0`. -/
theorem IntegralRepresentation.integrable_gauss_cos {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun t : ℝ => exp (-s * (t : ℂ) ^ 2) * cos ((t : ℂ) ^ 3 / 3)) :=
  (integrable_exp_neg_mul_sq hs).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun t => IntegralRepresentation.norm_gauss_cos_le s t)

/-- Symmetrization of an integral over `[-R, R]`. -/
theorem IntegralRepresentation.integral_symm (f : ℝ → ℂ) (hf : Continuous f) (R : ℝ) :
    ∫ a in (-R)..R, f a = ∫ a in (0 : ℝ)..R, (f a + f (-a)) := by
  rw [intervalIntegral.integral_add (f := f) (g := fun a => f (-a)) (hf.intervalIntegrable _ _)
    ((hf.comp continuous_neg).intervalIntegrable _ _), intervalIntegral.integral_comp_neg, neg_zero,
    add_comm, intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

/-- The rectangle identity for the entire integrand `IntegralRepresentation.oscillatory x` with
primitive `G`: the integrals over `[-R, R]` and `[-R, R] + ci` differ by the two vertical edge
integrals. -/
private lemma IntegralRepresentation.gauss_rectangle {x : ℝ} {G : ℂ → ℂ}
    (hG : ∀ w, HasDerivAt G (IntegralRepresentation.oscillatory x w) w)
    (hoc : Continuous (IntegralRepresentation.oscillatory x)) (c R : ℝ) :
    (∫ a in (-R)..R, IntegralRepresentation.oscillatory x a) - ∫ a in (-R)..R,
        IntegralRepresentation.oscillatory x (a + c * I) =
      -(∫ b in (0 : ℝ)..c, I * IntegralRepresentation.oscillatory x (R + b * I)) +
        ∫ b in (0 : ℝ)..c, I * IntegralRepresentation.oscillatory x ((-R : ℝ) + b * I) := by
  have h1 := IntegralRepresentation.integral_line hG hoc 0 1 (-R) R
  have h2 := IntegralRepresentation.integral_line hG hoc (c * I) 1 (-R) R
  have h3 := IntegralRepresentation.integral_line hG hoc R I 0 c
  have h4 := IntegralRepresentation.integral_line hG hoc (-R : ℝ) I 0 c
  simp only [one_mul, mul_one, zero_add, ofReal_zero, zero_mul, add_zero] at h1 h2 h3 h4
  have e2 : ∫ a in (-R)..R, IntegralRepresentation.oscillatory x (a + c * I) =
      ∫ r in (-R)..R, IntegralRepresentation.oscillatory x (c * I + r) := by
    refine intervalIntegral.integral_congr fun a _ => ?_; simp only [add_comm]
  rw [e2, h1, h2, h3, h4]
  push_cast
  ring_nf

/-- The two vertical edge integrals of `IntegralRepresentation.gauss_rectangle` tend to `0` as
`R → ∞`. -/
private lemma IntegralRepresentation.gauss_vertical_tendsto {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    Tendsto (fun R : ℝ =>
        -(∫ b in (0 : ℝ)..c, I * IntegralRepresentation.oscillatory x (R + b * I)) +
      ∫ b in (0 : ℝ)..c, I *
          IntegralRepresentation.oscillatory x ((-R : ℝ) + b * I)) atTop (𝓝 0) := by
  set V : ℝ → ℂ := fun s => ∫ b in (0 : ℝ)..c, I * IntegralRepresentation.oscillatory x (s + b * I)
  have hV : ∀ s : ℝ, 1 ≤ s ^ 2 → ‖V s‖ ≤ Real.exp (c ^ 3 / 3) / s ^ 2 := fun s hs =>
    IntegralRepresentation.vertical_bound hx hc hs
  have hb : Tendsto (fun R : ℝ => Real.exp (c ^ 3 / 3) / R ^ 2) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.exp (c ^ 3 / 3))).div_atTop (tendsto_pow_atTop two_ne_zero)
  have h1 : Tendsto V atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1] with R hR
    exact hV R (by nlinarith)
  have h2 : Tendsto (fun R => V (-R)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1] with R hR
    have := hV (-R) (by nlinarith)
    rwa [neg_sq] at this
  have h := h1.neg.add h2
  rw [neg_zero, add_zero] at h
  exact h

/-- Real case of 9.5.7: `Ai(x) = e^{-ζ}/π ∫₀^∞ e^{-√x t²} cos(t³/3) dt` for `x > 0`. -/
theorem IntegralRepresentation.gauss_real {x : ℝ} (hx : 0 < x) :
    airyAi x = exp (-(2 / 3 * (Real.sqrt x : ℂ) ^ 3)) / π *
      ∫ t : ℝ in Ioi 0, exp (-(Real.sqrt x : ℂ) * (t : ℂ) ^ 2) * cos ((t : ℂ) ^ 3 / 3) := by
  set c := Real.sqrt x with hcdef
  have hc0 : 0 < c := Real.sqrt_pos.mpr hx
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ w, HasDerivAt G (IntegralRepresentation.oscillatory x w) w := by
    have hd : Differentiable ℂ (IntegralRepresentation.oscillatory x) := by
        unfold IntegralRepresentation.oscillatory; fun_prop
    obtain ⟨g, hg⟩ := hd.isExactOn_univ
    exact ⟨g, fun w => hg w (mem_univ w)⟩
  have hoc := IntegralRepresentation.continuous_oscillatory x
  set k : ℝ → ℂ := fun t => exp (-(c : ℂ) * (t : ℂ) ^ 2) * cos ((t : ℂ) ^ 3 / 3)
  have hrect := IntegralRepresentation.gauss_rectangle hG hoc c
  -- limits
  have hlim1 : Tendsto (fun R : ℝ => ∫ a in (-R)..R, IntegralRepresentation.oscillatory x a) atTop
      (𝓝 (2 * (π * airyAi x))) := by
    have h := (airyAi_cos_integral x).tendsto.const_mul 2
    refine h.congr fun R => ?_
    rw [IntegralRepresentation.integral_symm (fun a : ℝ => IntegralRepresentation.oscillatory x a)
        (hoc.comp continuous_ofReal),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [IntegralRepresentation.oscillatory_add_neg]
  have hkint : Integrable k :=
      IntegralRepresentation.integrable_gauss_cos (s := (c : ℂ)) (by simpa using hc0)
  have hlim2 : Tendsto
      (fun R : ℝ => ∫ a in (-R)..R, IntegralRepresentation.oscillatory x (a + c * I)) atTop
      (𝓝 (2 * exp (-(2 / 3 * (c : ℂ) ^ 3)) * ∫ t : ℝ in Ioi 0, k t)) := by
    have h := (intervalIntegral_tendsto_integral_Ioi 0 hkint.integrableOn tendsto_id).const_mul
      (2 * exp (-(2 / 3 * (c : ℂ) ^ 3)))
    refine h.congr fun R => ?_
    have hcont : Continuous fun a : ℝ => IntegralRepresentation.oscillatory x (a + c * I) := by
      unfold IntegralRepresentation.oscillatory; fun_prop
    rw [IntegralRepresentation.integral_symm
        (fun a : ℝ => IntegralRepresentation.oscillatory x (a + c * I)) hcont,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun a _ => ?_
    simp only [k]
    rw [hcdef, IntegralRepresentation.oscillatory_shift hx.le,
        IntegralRepresentation.oscillatory_shift hx.le, ← hcdef, Complex.cos]
    push_cast
    ring_nf
  have hVlim := IntegralRepresentation.gauss_vertical_tendsto (x := x) hx.le hc0.le
  have huniq := tendsto_nhds_unique (hlim1.sub hlim2) (hVlim.congr fun R => (hrect R).symm)
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_mul_eq_mul_div, eq_div_iff hpi]
  linear_combination huniq / 2


/-- Identity theorem from the positive reals: two functions holomorphic on an open preconnected
set containing `1` that agree at its positive real points agree on the whole set. -/
theorem IntegralRepresentation.eqOn_of_pos_real {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (h1 : (1 : ℂ) ∈ U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (heq : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ U → f x = g x) : EqOn f g U := by
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hUc h1 ?_
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    simpa using Complex.tendsto_ofReal_nhdsNE 1
  apply ht.frequently
  apply Eventually.frequently
  have hU1 : (fun r : ℝ => (r : ℂ)) ⁻¹' U ∈ 𝓝 (1 : ℝ) :=
    continuous_ofReal.continuousAt.preimage_mem_nhds (by rw [ofReal_one]; exact hU.mem_nhds h1)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ)), nhdsWithin_le_nhds hU1]
    with r hr hrU
  exact heq r hr hrU


/-- `ζ(x) = (2/3) (√x)³` for positive real `x`. -/
theorem IntegralRepresentation.zeta_ofReal {x : ℝ} (hx : 0 ≤ x) :
    airyZetaComplex x = 2 / 3 * (Real.sqrt x : ℂ) ^ 3 := by
  rw [airyZetaComplex, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx,
    rpow_three_halves_eq hx]
  push_cast; ring

/-! ### The cubic form 9.5.6

For `x > 0` the substitution `s = t³/3` turns 9.5.6 into Schläfli's integral for `K_{1/3}`
(9.6.2); the sector `|ph z| < π/6` follows by the identity theorem, and `z = 0` by continuity.
-/

section CubicForm

open DLMF.Bessel
/-- The substitution `s = t³/3` in Schläfli's integral for `K_{-1/3}(ζ)`: the transformed
integrand is `3 · 3^{2/3} exp(-t³/3 - x³/(3t³))`. -/
private lemma IntegralRepresentation.cubic_point {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 < t) :
    (|(3 : ℝ)| * t ^ ((3 : ℝ) - 1)) •
      (exp (-((3⁻¹ * t ^ (3 : ℝ) : ℝ) : ℂ) -
          (airyZeta x : ℂ) ^ 2 / (4 * ((3⁻¹ * t ^ (3 : ℝ) : ℝ) : ℂ))) *
        ((3⁻¹ * t ^ (3 : ℝ) : ℝ) : ℂ) ^ (-(-1 / 3 : ℂ) - 1)) =
      ((3 * (3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        exp (-(t : ℂ) ^ 3 / 3 - (x : ℂ) ^ 3 / (3 * (t : ℂ) ^ 3)) := by
  have ht3 : t ^ (3 : ℝ) = t ^ 3 := Real.rpow_natCast t 3
  have ht2 : t ^ ((3 : ℝ) - 1) = t ^ 2 := by
    rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [ht3, ht2, abs_of_pos (by norm_num : (0 : ℝ) < 3), Complex.real_smul]
  have hs : 0 < 3⁻¹ * t ^ 3 := by positivity
  have hpow : ((3⁻¹ * t ^ 3 : ℝ) : ℂ) ^ (-(-1 / 3 : ℂ) - 1) =
      (((3 : ℝ) ^ (2 / 3 : ℝ) * (t ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [show -(-1 / 3 : ℂ) - 1 = ((-(2 / 3) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hs.le]
    congr 1
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_neg, ← Real.rpow_natCast t 3, ← Real.rpow_mul ht.le,
      show ((3 : ℕ) : ℝ) * -(2 / 3) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le,
      Real.rpow_natCast]
  have hX2 : (airyZeta x : ℂ) ^ 2 = 4 * ((x : ℂ) ^ 3 / 9) := by
    rw [← airyZeta_sq_div_four hx.le]; ring
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hexp : -((3⁻¹ * t ^ 3 : ℝ) : ℂ) - (airyZeta x : ℂ) ^ 2 / (4 * ((3⁻¹ * t ^ 3 : ℝ) : ℂ)) =
      -(t : ℂ) ^ 3 / 3 - (x : ℂ) ^ 3 / (3 * (t : ℂ) ^ 3) := by
    rw [hX2]; push_cast; field_simp; ring
  rw [hpow, hexp]
  push_cast
  field_simp

/-- Real case of 9.5.6, via Schläfli's integral for `K_{1/3}`. -/
theorem IntegralRepresentation.cubic_real {x : ℝ} (hx : 0 < x) :
    airyAi x = Real.sqrt 3 / (2 * π) *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 - (x : ℂ) ^ 3 / (3 * (t : ℂ) ^ 3)) := by
  set X := airyZeta x with hXdef
  have hX : 0 < X := airyZeta_pos hx
  have hS := besselK_ofReal_eq_integral_schlafli hX (-1 / 3)
  have hK : besselK (-1 / 3) X = besselK (1 / 3) X := by
    rw [show (-1 / 3 : ℂ) = -(1 / 3) by ring, besselK_neg _ (Or.inl (by simpa using hX))]
  set h : ℝ → ℂ := fun s => exp (-(s : ℂ) - (X : ℂ) ^ 2 / (4 * s)) * (s : ℂ) ^ (-(-1 / 3 : ℂ) - 1)
    with hh
  have e1 := integral_comp_mul_left_Ioi h 0 (b := 3⁻¹) (by norm_num)
  have e2 := integral_comp_rpow_Ioi (fun y => h (3⁻¹ * y)) (p := 3) (by norm_num)
  rw [mul_zero, inv_inv] at e1
  have hpt : ∀ t : ℝ, 0 < t → (|(3 : ℝ)| * t ^ ((3 : ℝ) - 1)) • h (3⁻¹ * t ^ (3 : ℝ)) =
      ((3 * (3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        exp (-(t : ℂ) ^ 3 / 3 - (x : ℂ) ^ 3 / (3 * (t : ℂ) ^ 3)) :=
    fun t ht => IntegralRepresentation.cubic_point hx ht
  have hF : (3 : ℂ) * ∫ s : ℝ in Ioi 0, h s = ((3 * (3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 - (x : ℂ) ^ 3 / (3 * (t : ℂ) ^ 3)) := by
    calc (3 : ℂ) * ∫ s : ℝ in Ioi 0, h s = ∫ y : ℝ in Ioi 0, h (3⁻¹ * y) := by
          rw [e1, Complex.real_smul]; push_cast; ring
      _ = _ := e2.symm
      _ = ∫ t : ℝ in Ioi 0, ((3 * (3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
            exp (-(t : ℂ) ^ 3 / 3 - (x : ℂ) ^ 3 / (3 * (t : ℂ) ^ 3)) :=
          setIntegral_congr_fun measurableSet_Ioi hpt
      _ = _ := integral_const_mul _ _
  have hhalf : ((X : ℂ) / 2) ^ (-1 / 3 : ℂ) =
      ((((3 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt x)⁻¹ : ℝ) : ℂ) := by
    rw [show (-1 / 3 : ℂ) = ((-(1 / 3) : ℝ) : ℂ) by push_cast; ring, hXdef,
      half_airyZeta_cpow hx.le, Real.rpow_neg (by unfold airyZeta; positivity),
      half_airyZeta_rpow_third hx.le]
  rw [airyAi_eq_besselK hx, ← hXdef, ← hK, hS, hhalf]
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h33 : (3 : ℝ) ^ (-(1 / 3 : ℝ)) * (3 : ℝ) ^ (1 : ℝ) = (3 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have h3p : 0 < (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  rw [Real.rpow_one] at h33
  have hI : ∫ s : ℝ in Ioi 0, h s = (((3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 - (x : ℂ) ^ 3 / (3 * (t : ℂ) ^ 3)) := by
    have := hF; push_cast at this; linear_combination this / 3
  rw [hI, sqrt_div_three hx.le, ← h33]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsx' : (Real.sqrt x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsx.ne'
  push_cast
  field_simp


/-- The open sector `|arg z| < α` (origin excluded), `0 < α ≤ π`. -/
@[expose]
noncomputable def IntegralRepresentation.sector (α : ℝ) : Set ℂ :=
    slitPlane ∩ (fun z : ℂ => |arg z|) ⁻¹' Iio α

/-- The defining equation of `sector`. -/
theorem IntegralRepresentation.sector_def (α : ℝ) :
    IntegralRepresentation.sector α = slitPlane ∩ (fun z : ℂ => |arg z|) ⁻¹' Iio α := rfl

/-- The sector is open. -/
theorem IntegralRepresentation.isOpen_sector (α : ℝ) : IsOpen (IntegralRepresentation.sector α) :=
  ContinuousOn.isOpen_inter_preimage (fun _ hz => (continuousAt_arg hz).abs.continuousWithinAt)
    isOpen_slitPlane isOpen_Iio

/-- Membership in the sector. -/
theorem IntegralRepresentation.mem_sector {α : ℝ} (hα : α ≤ π) {z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < α) :
    z ∈ IntegralRepresentation.sector α := by
  refine ⟨mem_slitPlane_iff_arg.mpr ⟨fun h => ?_, hz0⟩, hz⟩
  rw [h, abs_of_pos Real.pi_pos] at hz; linarith

/-- The sector is preconnected (the image of a strip under `exp`). -/
theorem IntegralRepresentation.isPreconnected_sector {α : ℝ} (hα : α ≤ π) :
    IsPreconnected (IntegralRepresentation.sector α) := by
  have hS : IsPreconnected (im ⁻¹' Ioo (-α) α) :=
    ((convex_Ioo _ _).linear_preimage imLm).isPreconnected
  have himg : exp '' (im ⁻¹' Ioo (-α) α) = IntegralRepresentation.sector α := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : -α < w.im ∧ w.im < α := hw
      have hlog : log (exp w) = w := log_exp (by linarith) (by linarith)
      have harg : arg (exp w) = w.im := by rw [← log_im, hlog]
      exact IntegralRepresentation.mem_sector hα (exp_ne_zero w) (by rw [harg, abs_lt]; exact hw')
    · rintro ⟨hz, hz'⟩
      have hz0 : z ≠ 0 := slitPlane_ne_zero hz
      refine ⟨log z, ?_, exp_log hz0⟩
      have : |arg z| < α := hz'
      rw [mem_preimage, log_im, mem_Ioo]; exact abs_lt.mp this
  rw [← himg]
  exact hS.image _ continuous_exp.continuousOn

/-- `Re z³ ≥ 0` for `|arg z| ≤ π/6`. -/
theorem IntegralRepresentation.re_cube_nonneg {z : ℂ} (hz : |arg z| ≤ π / 6) : 0 ≤ (z ^ 3).re := by
  have h : z ^ 3 = ((‖z‖ ^ 3 : ℝ) : ℂ) * exp (((3 * arg z : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf
  rw [h, re_ofReal_mul, exp_ofReal_mul_I_re]
  refine mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
    linarith [abs_le.mp hz]

/-- The cubic integrand of 9.5.6 is dominated by `e^{-t³/3}` when `Re w³ ≥ 0`. -/
theorem IntegralRepresentation.norm_cubic_le {w : ℂ} (hw : 0 ≤ (w ^ 3).re) {t : ℝ} (ht : 0 < t) :
    ‖exp (-(t : ℂ) ^ 3 / 3 - w ^ 3 / (3 * (t : ℂ) ^ 3))‖ ≤ Real.exp (-(1 / 3) * t ^ 3) := by
  rw [norm_exp]
  apply Real.exp_le_exp.mpr
  have : (w ^ 3 / (3 * (t : ℂ) ^ 3)).re = (w ^ 3).re / (3 * t ^ 3) := by
    rw [show (3 * (t : ℂ) ^ 3) = ((3 * t ^ 3 : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]
  rw [sub_re, this]
  have h1 : (-(t : ℂ) ^ 3 / 3).re = -(1 / 3) * t ^ 3 := by
    rw [show (-(t : ℂ) ^ 3 / 3) = ((-(1 / 3) * t ^ 3 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  rw [h1]
  have : 0 ≤ (w ^ 3).re / (3 * t ^ 3) := by positivity
  linarith

/-- The majorant `e^{-t³/3}` is integrable on `(0, ∞)`. -/
theorem IntegralRepresentation.integrableOn_exp_neg_cube :
    IntegrableOn (fun t : ℝ => Real.exp (-(1 / 3) * t ^ 3)) (Ioi 0) := by
  have := ScorerExpansions.integrableOn_pow_exp 0 0 (b := 1 / 3) (by norm_num)
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp

/-- The case `z = 0` of 9.5.6, by continuity from the positive axis. -/
theorem IntegralRepresentation.cubic_zero :
    airyAi 0 = Real.sqrt 3 / (2 * π) *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 - (0 : ℂ) ^ 3 / (3 * (t : ℂ) ^ 3)) := by
  set Φ : ℂ → ℝ → ℂ := fun z t => exp (-(t : ℂ) ^ 3 / 3 - z ^ 3 / (3 * (t : ℂ) ^ 3)) with hΦ
  have h1 : Tendsto (fun x : ℝ => airyAi x) (𝓝[>] 0) (𝓝 (airyAi 0)) := by
    have := ((differentiable_airyAi.continuous.comp continuous_ofReal).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun x : ℝ => ∫ t : ℝ in Ioi 0, Φ x t) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in Ioi 0, Φ 0 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => Real.exp (-(1 / 3) * t ^ 3))
      (Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by simp only [hΦ]; fun_prop))
      ?_ IntegralRepresentation.integrableOn_exp_neg_cube ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact IntegralRepresentation.norm_cubic_le (by rw [← ofReal_pow, ofReal_re]; positivity) ht
    · refine Eventually.of_forall fun t => ?_
      have hc : Continuous fun x : ℝ => Φ x t := by simp only [hΦ]; fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 := (h2.const_mul (Real.sqrt 3 / (2 * π) : ℂ))
  refine tendsto_nhds_unique h1 (h3.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (IntegralRepresentation.cubic_real hx).symm

end CubicForm

/-- `Ai(z) = (√3/(2π)) ∫₀^∞ exp(-t³/3 - z³/(3t³)) dt` for `|arg z| < π/6`
(DLMF 9.5.6). -/
@[dlmf 9.5.E6]
theorem airyAi_cubic_integral {z : ℂ} (hz : |arg z| < π / 6) :
    airyAi z = Real.sqrt 3 / (2 * π) *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 3 / 3 - z ^ 3 / (3 * (t : ℂ) ^ 3)) := by
  by_cases hz0 : z = 0
  · subst hz0; exact IntegralRepresentation.cubic_zero
  have hπ := Real.pi_pos
  have hα : π / 6 ≤ π := by linarith
  set U := IntegralRepresentation.sector (π / 6)
  set Φ : ℂ → ℝ → ℂ := fun z t => exp (-(t : ℂ) ^ 3 / 3 - z ^ 3 / (3 * (t : ℂ) ^ 3)) with hΦ
  have hint : DifferentiableOn ℂ (fun z => ∫ t : ℝ in Ioi 0, Φ z t) U := by
    refine differentiableOn_integral_Ioi_of_locally_dominated
        (IntegralRepresentation.isOpen_sector _) 0
      (fun z _ => (Measurable.aestronglyMeasurable (by simp only [hΦ]; fun_prop)))
      (Eventually.of_forall fun t w _ => ?_) (fun z0 _ => ?_)
    · refine DifferentiableAt.differentiableWithinAt ?_
      simp only [hΦ]; fun_prop
    · refine ⟨U, (IntegralRepresentation.isOpen_sector _).mem_nhds ‹_›, fun t =>
          Real.exp (-(1 / 3) * t ^ 3),
        ?_, ?_⟩
      · have := ScorerExpansions.integrableOn_pow_exp 0 0 (b := 1 / 3) (by norm_num)
        refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
        simp
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
        rw [hΦ, norm_exp]
        apply Real.exp_le_exp.mpr
        have hw3 := IntegralRepresentation.re_cube_nonneg hw.2.le
        have : (w ^ 3 / (3 * (t : ℂ) ^ 3)).re = (w ^ 3).re / (3 * t ^ 3) := by
          rw [show (3 * (t : ℂ) ^ 3) = ((3 * t ^ 3 : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]
        rw [sub_re, this]
        have h1 : (-(t : ℂ) ^ 3 / 3).re = -(1 / 3) * t ^ 3 := by
          rw [show (-(t : ℂ) ^ 3 / 3) = ((-(1 / 3) * t ^ 3 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
        rw [h1]
        have : 0 ≤ (w ^ 3).re / (3 * t ^ 3) := by positivity
        linarith
  have hg : DifferentiableOn ℂ (fun z => Real.sqrt 3 / (2 * π) * ∫ t : ℝ in Ioi 0, Φ z t) U :=
    hint.const_mul _
  have h1U : (1 : ℂ) ∈ U := IntegralRepresentation.mem_sector hα one_ne_zero (by simp; positivity)
  have h := IntegralRepresentation.eqOn_of_pos_real (IntegralRepresentation.isOpen_sector _)
      (IntegralRepresentation.isPreconnected_sector hα)
    h1U differentiable_airyAi.differentiableOn hg
    (fun x hx _ => by rw [IntegralRepresentation.cubic_real hx])
        (IntegralRepresentation.mem_sector hα hz0 hz)
  exact h

/-- `Ai(z) = (e^{-ζ}/π) ∫₀^∞ exp(-z^{1/2} t²) cos(t³/3) dt` for `|arg z| < π`, with
`ζ = (2/3) z^{3/2}` (DLMF 9.5.7). -/
@[dlmf 9.5.E7]
theorem airyAi_gaussian_cos_integral {z : ℂ} (hz : z ∈ slitPlane) :
    airyAi z = exp (-airyZetaComplex z) / π *
      ∫ t : ℝ in Ioi 0, exp (-z ^ (1 / 2 : ℂ) * (t : ℂ) ^ 2) * cos ((t : ℂ) ^ 3 / 3) := by
  set Φ : ℂ → ℝ → ℂ := fun z t => exp (-z ^ (1 / 2 : ℂ) * (t : ℂ) ^ 2) * cos ((t : ℂ) ^ 3 / 3)
    with hΦ
  have hint : DifferentiableOn ℂ (fun z => ∫ t : ℝ in Ioi 0, Φ z t) slitPlane := by
    refine differentiableOn_integral_Ioi_of_locally_dominated isOpen_slitPlane 0
      (fun z _ => Continuous.aestronglyMeasurable (by simp only [hΦ]; fun_prop))
      (Eventually.of_forall fun t w hw => ?_) (fun z0 hz0 => ?_)
    · refine DifferentiableAt.differentiableWithinAt ?_
      simp only [hΦ]
      exact ((((differentiableAt_id.cpow (differentiableAt_const _) hw).neg).mul
        (differentiableAt_const _)).cexp).mul (differentiableAt_const _)
    · set δ := (z0 ^ (1 / 2 : ℂ)).re / 2
      have hδ : 0 < δ := half_pos (Carlson.re_cpow_half_pos hz0)
      have hc : ContinuousAt (fun w : ℂ => (w ^ (1 / 2 : ℂ)).re) z0 :=
        continuous_re.continuousAt.comp
          (differentiableAt_id.cpow (differentiableAt_const _) hz0).continuousAt
      refine ⟨(fun w : ℂ => (w ^ (1 / 2 : ℂ)).re) ⁻¹' Ioi δ,
        hc.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self (Carlson.re_cpow_half_pos hz0))), fun t =>
            Real.exp (-δ * t ^ 2),
        (integrable_exp_neg_mul_sq hδ).integrableOn, Eventually.of_forall fun t w hw => ?_⟩
      refine (IntegralRepresentation.norm_gauss_cos_le _ t).trans (Real.exp_le_exp.mpr ?_)
      have hw' : δ < (w ^ (1 / 2 : ℂ)).re := hw
      nlinarith [sq_nonneg t]
  have hg : DifferentiableOn ℂ (fun z => exp (-airyZetaComplex z) / π *
      ∫ t : ℝ in Ioi 0, Φ z t) slitPlane := fun w hw =>
    ((((RotatedExpansions.differentiableAt_zeta hw).neg.cexp).div_const
        _).differentiableWithinAt).mul
      (hint w hw)
  have h := IntegralRepresentation.eqOn_of_pos_real isOpen_slitPlane
      (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane differentiable_airyAi.differentiableOn hg
    (fun x hx _ => by
      rw [IntegralRepresentation.gauss_real hx, IntegralRepresentation.zeta_ofReal hx.le]
      simp only [hΦ, Carlson.ofReal_cpow_half hx.le]) hz
  exact h

/-- `log (r e^{iθ}) = log r + iθ` for `r > 0`, `|θ| < π`. -/
theorem IntegralRepresentation.log_ofReal_mul_exp {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : |θ| < π) :
    log ((r : ℂ) * exp (θ * I)) = Real.log r + θ * I := by
  rw [log_ofReal_mul hr (exp_ne_zero _), log_exp (by simp; linarith [neg_abs_le θ])
    (by simp; linarith [le_abs_self θ])]

/-- The pointwise substitution behind 9.5.8. -/
theorem IntegralRepresentation.laplace_pointwise {z : ℂ} (hz0 : z ≠ 0) {θ : ℝ} (hθ : |θ| < π)
    (hΛ : log 2 + airyLogZeta z = ((log 2 + airyLogZeta z).re : ℂ) - θ * I) {r : ℝ} (hr : 0 < r) :
    Complex.exp (-(((Real.exp (log 2 + airyLogZeta z).re : ℝ) : ℂ) * r)) •
        RotatedExpansions.kernel (5 / 6) (-1 / 6) ((r : ℂ) * exp (θ * I)) =
      exp ((log 2 + airyLogZeta z) / 6 + log 2 / 6) *
        (exp (-((Real.exp (log 2 + airyLogZeta z).re * r : ℝ) : ℂ)) *
          (((Real.exp (log 2 + airyLogZeta z).re * r : ℝ) : ℂ) ^ (-1 / 6 : ℂ)) *
          (2 + ((Real.exp (log 2 + airyLogZeta z).re * r : ℝ) : ℂ) / airyZetaComplex z) ^
            (-1 / 6 : ℂ)) := by
  set Λ := log 2 + airyLogZeta z with hΛdef
  set ρ := Λ.re
  have hζ : airyZetaComplex z = exp Λ / 2 := by
    rw [hΛdef, exp_log_two_add_airyLogZeta hz0]; ring
  set v : ℂ := (r : ℂ) * exp (θ * I)
  set w : ℂ := 1 + v
  have hv0 : v ≠ 0 := RotatedExpansions.ofReal_mul_exp_ne_zero hr θ
  have hw : w ∈ slitPlane := StieltjesBounds.one_add_mem hr.le hθ
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hcr : 0 < Real.exp ρ * r := by positivity
  have h2w : 2 + ((Real.exp ρ * r : ℝ) : ℂ) / airyZetaComplex z = ((2 : ℝ) : ℂ) * w := by
    rw [hζ]
    have : ((Real.exp ρ * r : ℝ) : ℂ) / (exp Λ / 2) = 2 * v := by
      rw [show v = (r : ℂ) * exp (θ * I) from rfl, hΛ]
      push_cast
      rw [exp_sub]
      field_simp
    rw [this]; push_cast; ring
  rw [h2w, smul_eq_mul, RotatedExpansions.kernel, cpow_def_of_ne_zero hv0, cpow_def_of_ne_zero hw0,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hcr.ne'),
    cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hw0),
    log_ofReal_mul (by norm_num) hw0, ← ofReal_log hcr.le, Real.log_mul (Real.exp_pos _).ne' hr.ne',
    Real.log_exp, IntegralRepresentation.log_ofReal_mul_exp hr hθ]
  simp only [← exp_add]
  congr 1
  rw [show ((Real.log 2 : ℝ) : ℂ) = log 2 by rw [ofReal_log (by norm_num)]; norm_num]
  have hρ : (ρ : ℂ) = Λ + θ * I := by linear_combination -hΛ
  push_cast
  rw [hρ]
  ring


/-- The Laplace-type integral `Ai(z) = e^{-ζ} ζ^{-1/6} / (√π 48^{1/6} Γ(5/6))
∫₀^∞ e^{-t} t^{-1/6} (2 + t/ζ)^{-1/6} dt` for `|arg z| < 2π/3` (DLMF 9.5.8). -/
@[dlmf 9.5.E8]
theorem airyAi_laplace_integral {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 2 * π / 3) :
    airyAi z = exp (-airyZetaComplex z) * exp (-airyLogZeta z / 6) /
      (Real.sqrt π * (48 : ℂ) ^ (1 / 6 : ℂ) * Gamma (5 / 6)) *
      ∫ t : ℝ in Ioi 0, exp (-t : ℂ) * (t : ℂ) ^ (-1 / 6 : ℂ) *
        (2 + (t : ℂ) / airyZetaComplex z) ^ (-1 / 6 : ℂ) := by
  set θ : ℝ := -(3 / 2 * arg z) with hθdef
  have hθ : |θ| < π := by
    rw [hθdef, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
  have hzθ : |3 / 2 * arg z + θ| < π / 2 := by
    rw [hθdef, add_neg_cancel, abs_zero]; positivity
  have h := RotatedExpansions.eq_of_anchor differentiable_airyAi _ _ (5 / 6) (-1 / 6) (by norm_num)
    (fun w hw harg => RotatedExpansions.airyAi_anchor hw harg) hθ hz0 hzθ
  rw [h]
  set Λ := log 2 + airyLogZeta z with hΛdef
  set ρ := Λ.re with hρdef
  have hΛ : Λ = (ρ : ℂ) - θ * I := by
    apply Complex.ext
    · simp [hρdef]
    · rw [hΛdef, im_log_two_add_airyLogZeta]; simp [hθdef]
  have hW : exp (Λ + θ * I) = ((Real.exp ρ : ℝ) : ℂ) := by
    rw [hΛ, sub_add_cancel, ofReal_exp]
  rw [hW]
  set J : ℝ → ℂ := fun t => exp (-t : ℂ) * (t : ℂ) ^ (-1 / 6 : ℂ) *
        (2 + (t : ℂ) / airyZetaComplex z) ^ (-1 / 6 : ℂ) with hJ
  have hlap : RotatedExpansions.laplace (5 / 6) (-1 / 6) θ (Real.exp ρ) =
      exp (Λ / 6 + log 2 / 6) * (((Real.exp ρ)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ in Ioi 0, J t := by
    rw [RotatedExpansions.laplace]
    have hc := Real.exp_pos ρ
    calc _ = ∫ r : ℝ in Ioi 0, exp (Λ / 6 + log 2 / 6) * J (Real.exp ρ * r) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [IntegralRepresentation.laplace_pointwise hz0 hθ hΛ hr]
      _ = _ := by
          rw [integral_const_mul, integral_comp_mul_left_Ioi J 0 hc, mul_zero, Complex.real_smul]
          ring
  rw [hlap]
  have hG : Gamma (((5 / 6 : ℝ)) : ℂ) = Gamma (5 / 6) := by push_cast; ring_nf
  rw [hG]
  have key : (3 : ℂ) ^ (-1 / 6 : ℂ) * exp (2 / 3 * airyLogZeta z - airyZetaComplex z) *
      exp (θ * I) * exp (Λ / 6 + log 2 / 6) * (((Real.exp ρ)⁻¹ : ℝ) : ℂ) =
      exp (-airyZetaComplex z) * exp (-airyLogZeta z / 6) / (48 : ℂ) ^ (1 / 6 : ℂ) := by
    have hρ : (ρ : ℂ) = Λ + θ * I := by linear_combination -hΛ
    have h48 : log (48 : ℂ) = 4 * log 2 + log 3 := by
      rw [show (48 : ℂ) = ((48 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← ofReal_log (by norm_num),
        ← ofReal_log (by norm_num), ← ofReal_log (by norm_num),
        show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      push_cast; ring
    rw [cpow_def_of_ne_zero (by norm_num), cpow_def_of_ne_zero (by norm_num), ofReal_inv,
      ofReal_exp, ← exp_neg, hρ, h48]
    simp only [← exp_add, ← exp_sub]
    congr 1
    rw [hΛdef]
    ring
  have hpi : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  linear_combination ((∫ t : ℝ in Ioi 0, J t) / ((Real.sqrt π : ℂ) * Gamma (5 / 6))) * key

end DLMF.Airy
