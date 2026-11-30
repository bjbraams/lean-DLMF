/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.VerticalBounds
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral

import DLMF.Gamma.RecipGammaDeriv
import DLMF.Gamma.MellinBarnes
import DLMF.Gamma.BetaFunction.Cosine
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import DLMF.Gamma.Integrals.BarnesIntegrals

/-!
# Gamma-ratio bounds and Ramanujan's integral (DLMF 5.13.4)

The Gamma-ratio bounds and holomorphic parameter dependence used for Ramanujan's integral
5.13.4. Barnes's beta integral, the vertical integral of `|Γ(a + it)|²` and Barnes's first lemma
(DLMF 5.13.1–5.13.3) live in `DLMF.Gamma.Integrals.BarnesIntegrals`.

## Main definitions

* `GammaShiftBound`: the two-sided comparison `c t^w Γ(t) ≤ Γ(t+w) ≤ C t^w Γ(t)` for large `t`.
* `ramanujanIntegrand`: the integrand of Ramanujan's integral 5.13.4.

## Main results

* `gammaShiftBound`
, `exists_Gamma_ratio_le`, `exists_norm_Gamma_ratio_le`: real and complex
  Gamma-ratio bounds `Γ(t+α)/Γ(t+β) = O(t^{α-β})`.
* `differentiableOn_integral_ramanujanIntegrand`: Ramanujan's integral is holomorphic in `a` on
  `Re(a+b+c+d) > 3`.
* `integral_cos_rpow_mul_cexp`: the integral `∫_{-π/2}^{π/2} cos^α x e^{iζx} dx` for all complex
  `ζ`.

## Upstream results

The proofs use `Complex.norm_Gamma_le_Gamma_re` from
`TauCeti.Analysis.SpecialFunctions.Gamma.Vertical`.
-/

public section

open Complex MeasureTheory Filter

open scoped Real Topology ComplexConjugate

noncomputable section

namespace DLMF.Gamma

section Ramanujan

open Set FourierTransform
open scoped Interval

/-! ### Ramanujan's integral 5.13.4

For real parameters with `a + c > 1` and `b + d > 2`, the factor `1/(Γ(a+x)Γ(c-x))` is a
multiple of the Fourier transform of the kernel `1_{(-π/2,π/2]} cos^{a+c-2}φ e^{i(c-a)φ}`, by the
Cauchy-type integral `∫ cos^α x e^{iζx} dx` (5.12.5 continued to complex `ζ`). The
multiplication formula `∫ 𝓕h · G = ∫ h · 𝓕G` and Fourier inversion then reduce the integral to
one more Cauchy integral. The parameters are continued one at a time to complex values: the
integral is holomorphic in each parameter on `re(a+b+c+d) > 3`, by locally uniform tail bounds
from log-convexity of `Γ` and the reflection formula. -/

namespace RamanujanIntegral

/-- `∏ₖ (1 + y²/(x + k)²)` is monotone in `|y|`: it is at most its value at `Y ≥ |y|`. -/
theorem gammaVertProd_le_of_abs_le {x y Y : ℝ} (hx : 0 < x) (hy : |y| ≤ Y) :
    gammaVertProd x y ≤ gammaVertProd x Y := by
  refine le_of_tendsto_of_tendsto' (tendsto_prod_gammaVertProd x y)
    (tendsto_prod_gammaVertProd x Y) fun n => ?_
  refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
  have h1 : 0 < x + k := by positivity
  have : y ^ 2 ≤ Y ^ 2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  gcongr

/-- A lower bound for `|Γ|` near the real axis: `Γ(x) ≤ √P(x₁,Y) |Γ(x+iy)|`. -/
theorem Gamma_re_le_mul_norm_Gamma {x₁ Y : ℝ} (hx₁ : 0 < x₁) {z : ℂ} (hz : x₁ ≤ z.re)
    (hy : |z.im| ≤ Y) :
    Real.Gamma z.re ≤ Real.sqrt (gammaVertProd x₁ Y) * ‖Complex.Gamma z‖ := by
  have hzr : 0 < z.re := hx₁.trans_le hz
  have h := norm_Gamma_sq_eq hzr z.im
  rw [show ((z.re : ℂ) + I * z.im) = z by rw [mul_comm]; exact re_add_im z] at h
  have hP1 := one_le_gammaVertProd z.re z.im
  have hP : gammaVertProd z.re z.im ≤ gammaVertProd x₁ Y :=
    (gammaVertProd_anti hx₁ hz z.im).trans (gammaVertProd_le_of_abs_le hx₁ hy)
  have hG := Real.Gamma_pos_of_pos hzr
  have h2 : Real.Gamma z.re ^ 2 ≤ (Real.sqrt (gammaVertProd x₁ Y) * ‖Complex.Gamma z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), h]
    have hpos : 0 < gammaVertProd z.re z.im := by linarith
    rw [mul_div_assoc']
    rw [le_div_iff₀ hpos]
    have := sq_nonneg (Real.Gamma z.re)
    nlinarith
  exact (pow_le_pow_iff_left₀ hG.le (by positivity) two_ne_zero).1 h2

/-- `1/Γ(z) = Γ(1-z) sin(πz)/π` for `re z < 1`. -/
theorem recip_Gamma_eq_reflect {z : ℂ} (hz : z.re < 1) :
    (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (π * z) / π := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases hs : Complex.sin (π * z) = 0
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 hs
    have hzk : z = k := by
      rw [mul_comm] at hk; exact mul_right_cancel₀ hπ hk
    have hk0 : k ≤ 0 := by
      by_contra hk0
      have : (1 : ℝ) ≤ z.re := by rw [hzk]; simp; exact_mod_cast (Int.not_le.1 hk0)
      linarith
    obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hk0
    rw [hs, mul_zero, zero_div, inv_eq_zero, hzk, hn]
    simpa using Complex.Gamma_neg_nat_eq_zero n
  · have h := Complex.Gamma_mul_Gamma_one_sub z
    have hG : Complex.Gamma z ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h
      exact (div_ne_zero hπ hs) h.symm
    have h1 : Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (π * z) / π) = 1 := by
      rw [← mul_div_assoc, ← mul_assoc, h]; field_simp
    exact (eq_inv_of_mul_eq_one_right h1).symm

/-- `‖sin z‖ ≤ exp |im z|`. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by rw [norm_exp]; simp
  have h2 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by rw [norm_exp]; simp
  calc ‖(Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2‖
      ≤ (‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖) / 2 := by
        rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_two]
        gcongr; exact norm_sub_le _ _
    _ ≤ Real.exp |z.im| := by
        rw [h1, h2]
        have := Real.exp_le_exp.2 (le_abs_self z.im)
        have := Real.exp_le_exp.2 (neg_le_abs z.im)
        linarith

/-- Two-sided comparison `c t^w Γ(t) ≤ Γ(t+w) ≤ C t^w Γ(t)` for large `t`. -/
@[expose]
def GammaShiftBound (w : ℝ) : Prop :=
  ∃ c C T : ℝ, 0 < c ∧ 0 < T ∧ ∀ t : ℝ, T ≤ t →
    c * t ^ w * Real.Gamma t ≤ Real.Gamma (t + w) ∧ Real.Gamma (t + w) ≤ C * t ^ w * Real.Gamma t

/-- For `0 ≤ s ≤ 1`, `Γ(t + s)` is comparable to `t^s Γ(t)` for large `t`. -/
theorem gammaShiftBound_of_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : GammaShiftBound s := by
  refine ⟨1 / 2, 1, 1, by norm_num, one_pos, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hG := Real.Gamma_pos_of_pos hx0
  rcases hs0.lt_or_eq with hs0 | rfl
  · rcases hs1.lt_or_eq with hs1 | rfl
    · have hup : Real.Gamma (x + s) ≤ x ^ s * Real.Gamma x := by
        have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x) (t := x + 1)
          (a := 1 - s) (b := s) hx0 (by linarith) (by linarith) hs0 (by ring)
        rw [show (1 - s) * x + s * (x + 1) = x + s by ring, Real.Gamma_add_one hx0.ne',
          Real.mul_rpow hx0.le hG.le] at h
        calc Real.Gamma (x + s) ≤ Real.Gamma x ^ (1 - s) * (x ^ s * Real.Gamma x ^ s) := h
          _ = x ^ s * (Real.Gamma x ^ (1 - s) * Real.Gamma x ^ s) := by ring
          _ = x ^ s * Real.Gamma x := by
            rw [← Real.rpow_add hG, sub_add_cancel, Real.rpow_one]
      have hxs : 0 < x + s := by linarith
      have hGs := Real.Gamma_pos_of_pos hxs
      have hlow : x * Real.Gamma x ≤ (x + s) ^ (1 - s) * Real.Gamma (x + s) := by
        have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x + s)
          (t := x + s + 1) (a := s) (b := 1 - s) hxs (by linarith) hs0 (by linarith) (by ring)
        rw [show s * (x + s) + (1 - s) * (x + s + 1) = x + 1 by ring,
          Real.Gamma_add_one hx0.ne', Real.Gamma_add_one hxs.ne',
          Real.mul_rpow hxs.le hGs.le] at h
        calc x * Real.Gamma x ≤ Real.Gamma (x + s) ^ s *
              ((x + s) ^ (1 - s) * Real.Gamma (x + s) ^ (1 - s)) := h
          _ = (x + s) ^ (1 - s) * (Real.Gamma (x + s) ^ s * Real.Gamma (x + s) ^ (1 - s)) := by
            ring
          _ = (x + s) ^ (1 - s) * Real.Gamma (x + s) := by
            rw [← Real.rpow_add hGs, add_sub_cancel, Real.rpow_one]
      refine ⟨?_, by linarith⟩
      -- `x^s (x+s)^{1-s} ≤ 2x`
      have h1 : (x + s) ^ (1 - s) ≤ (2 * x) ^ (1 - s) :=
        Real.rpow_le_rpow hxs.le (by linarith) (by linarith)
      have h2 : (2 * x) ^ (1 - s) ≤ 2 * x ^ (1 - s) := by
        rw [Real.mul_rpow (by norm_num) hx0.le]
        gcongr
        calc (2 : ℝ) ^ (1 - s) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have h3 : x ^ s * x ^ (1 - s) = x := by
        rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]
      have hxs' : 0 < x ^ s := by positivity
      have key : x ^ s * (x + s) ^ (1 - s) ≤ 2 * x := by
        calc x ^ s * (x + s) ^ (1 - s) ≤ x ^ s * (2 * x ^ (1 - s)) := by gcongr; linarith
          _ = 2 * (x ^ s * x ^ (1 - s)) := by ring
          _ = 2 * x := by rw [h3]
      have hpow : 0 < (x + s) ^ (1 - s) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlow hxs'.le]
    · rw [Real.rpow_one, Real.Gamma_add_one hx0.ne']
      constructor <;> nlinarith
  · simp only [Real.rpow_zero, add_zero]
    constructor <;> nlinarith

/-- If `Γ(t + w) ≍ t^w Γ(t)` for large `t`, then the same holds for `w + 1`. -/
theorem GammaShiftBound.add_one {w : ℝ} (h : GammaShiftBound w) : GammaShiftBound (w + 1) := by
  obtain ⟨c, C, T, hc, hT, hb⟩ := h
  refine ⟨c / 2, 2 * C, max T (2 * |w| + 1), by positivity, by positivity, fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have htw : 2 * |w| + 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := by linarith [abs_nonneg w]
  have hw1 : t / 2 ≤ t + w := by linarith [neg_abs_le w]
  have hw2 : t + w ≤ 2 * t := by linarith [le_abs_self w]
  obtain ⟨h1, h2⟩ := hb t htT
  have hG := Real.Gamma_pos_of_pos ht0
  have hpos : 0 < t ^ w * Real.Gamma t := by positivity
  rw [← add_assoc, Real.Gamma_add_one (by linarith), Real.rpow_add_one ht0.ne']
  constructor
  · calc c / 2 * (t ^ w * t) * Real.Gamma t = (t / 2) * (c * t ^ w * Real.Gamma t) := by ring
      _ ≤ (t + w) * Real.Gamma (t + w) := by gcongr; linarith
  · calc (t + w) * Real.Gamma (t + w) ≤ (2 * t) * (C * t ^ w * Real.Gamma t) := by
          gcongr
          · nlinarith [Real.Gamma_pos_of_pos (show 0 < t + w by linarith)]
      _ = 2 * C * (t ^ w * t) * Real.Gamma t := by ring

/-- If `Γ(t + w) ≍ t^w Γ(t)` for large `t`, then the same holds for `w - 1`. -/
theorem GammaShiftBound.sub_one {w : ℝ} (h : GammaShiftBound w) : GammaShiftBound (w - 1) := by
  obtain ⟨c, C, T, hc, hT, hb⟩ := h
  refine ⟨c / 2, 2 * C, max T (2 * |w| + 4), by positivity, by positivity, fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have htw : 2 * |w| + 4 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := by linarith [abs_nonneg w]
  have hw1 : t / 2 ≤ t + w - 1 := by linarith [neg_abs_le w]
  have hw2 : t + w - 1 ≤ 2 * t := by linarith [le_abs_self w]
  have hpos1 : 0 < t + w - 1 := by linarith
  obtain ⟨h1, h2⟩ := hb t htT
  have hG := Real.Gamma_pos_of_pos ht0
  have hrec : Real.Gamma (t + w) = (t + w - 1) * Real.Gamma (t + (w - 1)) := by
    rw [show t + w = (t + (w - 1)) + 1 by ring, Real.Gamma_add_one (by linarith)]; ring_nf
  have hpw : t ^ (w - 1) * t = t ^ w := by
    rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
  have hG1 := Real.Gamma_pos_of_pos (show 0 < t + (w - 1) by linarith)
  rw [hrec] at h1 h2
  rw [← hpw] at h1 h2
  constructor
  · nlinarith [Real.rpow_pos_of_pos ht0 (w - 1)]
  · nlinarith [Real.rpow_pos_of_pos ht0 (w - 1)]

/-- For every real `w`, `Γ(t + w)` is comparable to `t^w Γ(t)` for large `t`. -/
theorem gammaShiftBound (w : ℝ) : GammaShiftBound w := by
  have hb := gammaShiftBound_of_mem_Icc (Int.fract_nonneg w) (Int.fract_lt_one w).le
  have key : ∀ n : ℤ, GammaShiftBound (Int.fract w + n) := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa using hb
    | succ k ih => simpa [add_assoc] using ih.add_one
    | pred k ih =>
      have := ih.sub_one
      simpa [sub_eq_add_neg, add_assoc] using this
  simpa [Int.fract_add_floor] using key ⌊w⌋

/-- The real Gamma ratio bound `Γ(t+α)/Γ(t+β) = O(t^{α-β})`. -/
theorem exists_Gamma_ratio_le (α β : ℝ) : ∃ K T : ℝ, 0 ≤ K ∧ 0 < T ∧ ∀ t : ℝ, T ≤ t →
    Real.Gamma (t + α) ≤ K * t ^ (α - β) * Real.Gamma (t + β) := by
  obtain ⟨_, C, T₁, _, hT₁, h1⟩ := gammaShiftBound α
  obtain ⟨c, _, T₂, hc, hT₂, h2⟩ := gammaShiftBound β
  refine ⟨max C 1 / c, max T₁ T₂, by positivity, by positivity, fun t ht => ?_⟩
  have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : T₂ ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := by linarith
  have hG := Real.Gamma_pos_of_pos ht0
  have e : t ^ (α - β) * t ^ β = t ^ α := by rw [← Real.rpow_add ht0, sub_add_cancel]
  have hM : 0 < max C 1 := lt_max_of_lt_right one_pos
  calc Real.Gamma (t + α) ≤ C * t ^ α * Real.Gamma t := (h1 t ht1).2
    _ ≤ max C 1 * t ^ α * Real.Gamma t := by gcongr; exact le_max_left _ _
    _ = max C 1 / c * t ^ (α - β) * (c * t ^ β * Real.Gamma t) := by
        rw [← e]; field_simp
    _ ≤ max C 1 / c * t ^ (α - β) * Real.Gamma (t + β) := by
        gcongr; exact (h2 t ht2).1

/-- **Integrals against `1/Γ(a+t)` are holomorphic in `a`**, given an integrable majorant on a
closed disc of radius `2r` about `a₀`. -/
theorem differentiableAt_integral_recip_Gamma_mul {G : ℝ → ℂ} (hG : Continuous G) {a₀ : ℂ}
    {r : ℝ} (hr : 0 < r) {M : ℝ → ℝ} (hM : Integrable M)
    (hb : ∀ a ∈ Metric.closedBall a₀ (2 * r), ∀ t : ℝ,
      ‖(Complex.Gamma (a + t))⁻¹ * G t‖ ≤ M t) :
    DifferentiableAt ℂ (fun a : ℂ => ∫ t : ℝ, (Complex.Gamma (a + t))⁻¹ * G t) a₀ := by
  set g : ℂ → ℂ := fun s => (Complex.Gamma s)⁻¹
  have hg : Differentiable ℂ g := Complex.differentiable_one_div_Gamma
  set F : ℂ → ℝ → ℂ := fun a t => g (a + t) * G t with hF
  set F' : ℂ → ℝ → ℂ := fun a t => deriv g (a + t) * G t with hF'
  have hcont : ∀ a : ℂ, Continuous (F a) := fun a =>
    (hg.continuous.comp (by fun_prop : Continuous fun t : ℝ => a + (t : ℂ))).mul hG
  have hderiv : ∀ t : ℝ, ∀ a ∈ Metric.ball a₀ r, ‖F' a t‖ ≤ M t / r := by
    intro t a ha
    have hd : DiffContOnCl ℂ (fun w => g w * G t) (Metric.ball (a + t) r) :=
      (hg.mul_const (G t)).diffContOnCl
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le hr hd (C := M t) (fun w hw => by
      have hw' : w - t ∈ Metric.closedBall a₀ (2 * r) := by
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        rw [Metric.mem_ball, dist_eq_norm] at ha
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖w - t - a₀‖ = ‖(w - (a + t)) + (a - a₀)‖ := by ring_nf
          _ ≤ ‖w - (a + t)‖ + ‖a - a₀‖ := norm_add_le _ _
          _ ≤ 2 * r := by linarith
      have := hb (w - t) hw' t
      simpa [g] using this)
    have e : deriv (fun w => g w * G t) (a + t) = deriv g (a + t) * G t :=
      deriv_mul_const (hg (a + t)) (G t)
    rw [e] at h
    exact h
  have hball : Metric.ball a₀ r ⊆ Metric.closedBall a₀ (2 * r) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun t => M t / r) (Metric.ball_mem_nhds a₀ hr)
    (Eventually.of_forall fun a => (hcont a).aestronglyMeasurable)
    (hM.mono' (hcont a₀).aestronglyMeasurable (Eventually.of_forall fun t =>
      hb a₀ (Metric.mem_closedBall_self (by linarith)) t))
    (((measurable_deriv g).comp (by fun_prop : Continuous fun t : ℝ => a₀ + (t : ℂ)).measurable
      ).aestronglyMeasurable.mul hG.aestronglyMeasurable)
    (Eventually.of_forall fun t a ha => hderiv t a ha) (hM.div_const r)
    (Eventually.of_forall fun t a _ => by
      have h := ((hg (a + t)).hasDerivAt.comp a ((hasDerivAt_id a).add_const (t : ℂ))).mul_const
        (G t)
      simpa [F, F'] using h)
  exact key.2.differentiableAt

/-- A lower bound for `|Γ|` gives an upper bound for `1/|Γ|`. -/
theorem norm_recip_Gamma_le_of_re {Y : ℝ} {z : ℂ} (hz : 1 ≤ z.re) (hy : |z.im| ≤ Y) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ Real.sqrt (gammaVertProd 1 Y) / Real.Gamma z.re := by
  have h := Gamma_re_le_mul_norm_Gamma one_pos hz hy
  have hG := Real.Gamma_pos_of_pos (show 0 < z.re by linarith)
  have hn : 0 < ‖Complex.Gamma z‖ := by
    by_contra h0
    have : ‖Complex.Gamma z‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this, mul_zero] at h; linarith
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hn hG]
  linarith

/-- The reflection bound `1/|Γ(z)| ≤ |Γ(1-z)| e^{π|im z|}/π` for `re z < 1`. -/
theorem norm_recip_Gamma_le_reflect {z : ℂ} (hz : z.re < 1) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ ‖Complex.Gamma (1 - z)‖ * Real.exp (π * |z.im|) / π := by
  rw [recip_Gamma_eq_reflect hz, norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  have := norm_sin_le_exp_abs_im (π * z)
  simpa [abs_mul, abs_of_pos Real.pi_pos] using this

/-- The complex Gamma ratio bound `|Γ(t+u)| ≤ K t^{re(u-v)} |Γ(t+v)|` for large `t`. -/
theorem exists_norm_Gamma_ratio_le (u v : ℂ) : ∃ K T : ℝ, 0 ≤ K ∧ 0 < T ∧ ∀ t : ℝ, T ≤ t →
    ‖Complex.Gamma (t + u)‖ ≤ K * t ^ (u - v).re * ‖Complex.Gamma (t + v)‖ := by
  obtain ⟨K, T, hK, hT, h⟩ := exists_Gamma_ratio_le u.re v.re
  refine ⟨K * Real.sqrt (gammaVertProd 1 |v.im|), max T (|u.re| + |v.re| + 1), by positivity,
    by positivity, fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : |u.re| + |v.re| + 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := by linarith [abs_nonneg u.re, abs_nonneg v.re]
  have hu : 0 < ((t : ℂ) + u).re := by simp; linarith [neg_abs_le u.re, abs_nonneg v.re]
  have hv : 1 ≤ ((t : ℂ) + v).re := by simp; linarith [neg_abs_le v.re, abs_nonneg u.re]
  have h1 := Complex.norm_Gamma_le_Gamma_re hu
  have h2 := Gamma_re_le_mul_norm_Gamma one_pos hv (Y := |v.im|) (by simp)
  have h3 := h t htT
  simp only [add_re, ofReal_re] at h1 h2
  rw [sub_re]
  calc ‖Complex.Gamma (t + u)‖ ≤ Real.Gamma (t + u.re) := h1
    _ ≤ K * t ^ (u.re - v.re) * Real.Gamma (t + v.re) := h3
    _ ≤ K * t ^ (u.re - v.re) * (Real.sqrt (gammaVertProd 1 |v.im|) *
          ‖Complex.Gamma (t + v)‖) := by gcongr
    _ = _ := by ring

/-- If `x ≤ k y` with `k, y ≥ 0`, then `x / y ≤ k`. -/
theorem mul_recip_le_of_le_mul {x y k : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) (h : x ≤ k * y) :
    x * y⁻¹ ≤ k := by
  rcases hy.lt_or_eq with hy | rfl
  · rw [← div_eq_mul_inv, div_le_iff₀ hy]; exact h
  · simpa using hk

/-- The integrand of Ramanujan's integral 5.13.4. -/
@[expose]
def ramanujanIntegrand (a b c d : ℂ) (t : ℝ) : ℂ :=
  1 / (Complex.Gamma (a + t) * Complex.Gamma (b + t) * Complex.Gamma (c - t) *
    Complex.Gamma (d - t))

/-- The modulus of Ramanujan's integrand is the product of the moduli of the four reciprocal Gamma
factors. -/
theorem norm_ramanujanIntegrand (a b c d : ℂ) (t : ℝ) :
    ‖ramanujanIntegrand a b c d t‖ = ‖(Complex.Gamma (a + t))⁻¹‖ *
      ‖(Complex.Gamma (b + t))⁻¹‖ * ‖(Complex.Gamma (c - t))⁻¹‖ *
      ‖(Complex.Gamma (d - t))⁻¹‖ := by
  rw [ramanujanIntegrand, one_div, mul_inv, mul_inv, mul_inv, norm_mul, norm_mul, norm_mul]

/-- Reflecting `t ↦ -t` in Ramanujan's integrand swaps the pairs `(a, b)` and `(c, d)`. -/
theorem ramanujanIntegrand_neg (a b c d : ℂ) (u : ℝ) :
    ramanujanIntegrand a b c d (-u) = ramanujanIntegrand c d a b u := by
  simp only [ramanujanIntegrand, ofReal_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  ring_nf

/-- Ramanujan's integrand is symmetric in `a` and `b`. -/
theorem ramanujanIntegrand_swap (a b c d : ℂ) (t : ℝ) :
    ramanujanIntegrand a b c d t = ramanujanIntegrand b a c d t := by
  simp only [ramanujanIntegrand]; ring_nf

/-- A point of the closed ball of radius `ρ` about `a₀` has real part within `ρ` of `Re a₀` and `|Im
a| ≤ |Im a₀| + ρ`. -/
theorem re_im_of_mem_closedBall {a a₀ : ℂ} {ρ : ℝ} (ha : a ∈ Metric.closedBall a₀ ρ) :
    a₀.re - ρ ≤ a.re ∧ a.re ≤ a₀.re + ρ ∧ |a.im| ≤ |a₀.im| + ρ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at ha
  have h1 := abs_re_le_norm (a - a₀)
  have h2 := abs_im_le_norm (a - a₀)
  rw [sub_re, abs_le] at h1
  rw [sub_im] at h2
  refine ⟨by linarith [h1.1], by linarith [h1.2], ?_⟩
  have := abs_sub_abs_le_abs_sub a.im a₀.im
  linarith

/-- The right tail of Ramanujan's integrand, uniformly for `a` in a closed disc. -/
theorem right_tail (a₀ b c d : ℂ) (ρ : ℝ) : ∃ K T : ℝ, 0 ≤ K ∧ 0 < T ∧
    ∀ a ∈ Metric.closedBall a₀ ρ, ∀ t : ℝ, T ≤ t →
      ‖ramanujanIntegrand a b c d t‖ ≤ K * t ^ (2 - (a₀.re - ρ) - (b + c + d).re) := by
  set α := a₀.re - ρ with hα
  set Y := |a₀.im| + ρ
  obtain ⟨K1, T1, hK1, hT1, h1⟩ := exists_Gamma_ratio_le (1 - c.re) α
  obtain ⟨K2, T2, hK2, hT2, h2⟩ := exists_norm_Gamma_ratio_le (1 - d) b
  set P := Real.sqrt (gammaVertProd 1 Y)
  set Ec := Real.exp (π * |c.im|)
  set Ed := Real.exp (π * |d.im|)
  refine ⟨P * Ec * Ed / π ^ 2 * K1 * K2,
    max (max T1 T2) (max (|2 - α| + 1) (max (|c.re| + 1) (|d.re| + 1))), by positivity,
    by positivity, fun a ha t ht => ?_⟩
  obtain ⟨hre1, -, him⟩ := re_im_of_mem_closedBall ha
  have htT1 : T1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htT2 : T2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have htα : |2 - α| + 1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htc : |c.re| + 1 ≤ t := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) ht
  have htd : |d.re| + 1 ≤ t := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) ht
  have ht0 : 0 < t := by linarith [abs_nonneg c.re]
  have h2α : 2 ≤ t + α := by linarith [le_abs_self (2 - α)]
  have hGα := Real.Gamma_pos_of_pos (show 0 < t + α by linarith)
  -- the four factors
  have hA : ‖(Complex.Gamma (a + t))⁻¹‖ ≤ P / Real.Gamma (t + α) := by
    have h := norm_recip_Gamma_le_of_re (z := a + t) (Y := Y) (by simp; linarith)
      (by simpa using him)
    refine h.trans ?_
    have hmono : Real.Gamma (t + α) ≤ Real.Gamma (a + t : ℂ).re := by
      simp only [add_re, ofReal_re]
      exact Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.2 h2α)
        (mem_Ici.2 (by linarith)) (by linarith)
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hGα hmono
  have hC : ‖(Complex.Gamma (c - t))⁻¹‖ ≤ Real.Gamma (t + (1 - c.re)) * Ec / π := by
    have h := norm_recip_Gamma_le_reflect (z := c - t) (by simp; linarith [le_abs_self c.re])
    refine h.trans ?_
    have hre : 0 < (1 - (c - t)).re := by simp; linarith [le_abs_self c.re]
    have h' := Complex.norm_Gamma_le_Gamma_re hre
    simp only [sub_re, one_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h' ⊢
    rw [show 1 - (c.re - t) = t + (1 - c.re) by ring] at h'
    gcongr
  have hD : ‖(Complex.Gamma (d - t))⁻¹‖ ≤ ‖Complex.Gamma (t + (1 - d))‖ * Ed / π := by
    have h := norm_recip_Gamma_le_reflect (z := d - t) (by simp; linarith [le_abs_self d.re])
    rw [show (1 : ℂ) - (d - t) = t + (1 - d) by ring] at h
    simpa using h
  have hB : ‖(Complex.Gamma (b + t))⁻¹‖ = ‖Complex.Gamma (t + b)‖⁻¹ := by
    rw [norm_inv, add_comm]
  have hr1 := h1 t htT1
  have hr2 := h2 t htT2
  have hq1 : Real.Gamma (t + (1 - c.re)) * (Real.Gamma (t + α))⁻¹ ≤
      K1 * t ^ (1 - c.re - α) :=
    mul_recip_le_of_le_mul (by positivity) hGα.le hr1
  have hq2 : ‖Complex.Gamma (t + (1 - d))‖ * ‖Complex.Gamma (t + b)‖⁻¹ ≤
      K2 * t ^ (1 - d - b).re :=
    mul_recip_le_of_le_mul (by positivity) (norm_nonneg _) hr2
  have hexp : t ^ (1 - c.re - α) * t ^ (1 - d - b).re =
      t ^ (2 - (a₀.re - ρ) - (b + c + d).re) := by
    rw [← Real.rpow_add ht0]; congr 1; simp [hα]; ring
  rw [norm_ramanujanIntegrand, hB]
  have hGt : 0 ≤ Real.Gamma (t + (1 - c.re)) :=
    (Real.Gamma_pos_of_pos (by linarith [le_abs_self c.re])).le
  calc ‖(Complex.Gamma (a + t))⁻¹‖ * ‖Complex.Gamma (t + b)‖⁻¹ * ‖(Complex.Gamma (c - t))⁻¹‖ *
        ‖(Complex.Gamma (d - t))⁻¹‖
      ≤ (P / Real.Gamma (t + α)) * ‖Complex.Gamma (t + b)‖⁻¹ *
          (Real.Gamma (t + (1 - c.re)) * Ec / π) *
          (‖Complex.Gamma (t + (1 - d))‖ * Ed / π) := by gcongr
    _ = P * Ec * Ed / π ^ 2 *
          (Real.Gamma (t + (1 - c.re)) * (Real.Gamma (t + α))⁻¹) *
          (‖Complex.Gamma (t + (1 - d))‖ * ‖Complex.Gamma (t + b)‖⁻¹) := by
        field_simp
    _ ≤ P * Ec * Ed / π ^ 2 * (K1 * t ^ (1 - c.re - α)) * (K2 * t ^ (1 - d - b).re) := by
        gcongr
    _ = (P * Ec * Ed / π ^ 2 * K1 * K2) *
          t ^ (2 - (a₀.re - ρ) - (b + c + d).re) := by
        rw [← hexp]; ring

/-- The left tail of Ramanujan's integrand (in the reflected form), uniformly for `a` in a
closed disc. -/
theorem left_tail (a₀ b c d : ℂ) (ρ : ℝ) : ∃ K T : ℝ, 0 ≤ K ∧ 0 < T ∧
    ∀ a ∈ Metric.closedBall a₀ ρ, ∀ u : ℝ, T ≤ u →
      ‖ramanujanIntegrand c d a b u‖ ≤ K * u ^ (2 - (a₀.re - ρ) - (b + c + d).re) := by
  set α := a₀.re - ρ with hα
  set Y := |a₀.im| + ρ
  obtain ⟨K3, T3, hK3, hT3, h3⟩ := exists_Gamma_ratio_le (1 - α) c.re
  obtain ⟨K4, T4, hK4, hT4, h4⟩ := exists_norm_Gamma_ratio_le (1 - b) d
  set Pc := Real.sqrt (gammaVertProd 1 |c.im|)
  set Ea := Real.exp (π * Y)
  set Eb := Real.exp (π * |b.im|)
  refine ⟨Pc * Ea * Eb / π ^ 2 * K3 * K4,
    max (max T3 T4) (max (|a₀.re| + |ρ| + 2) (max (|b.re| + 1) (|c.re| + 1))), by positivity,
    by positivity, fun a ha u hu => ?_⟩
  obtain ⟨hre1, hre2, him⟩ := re_im_of_mem_closedBall ha
  have huT3 : T3 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have huT4 : T4 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hua : |a₀.re| + |ρ| + 2 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hub : |b.re| + 1 ≤ u := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) hu
  have huc : |c.re| + 1 ≤ u := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) hu
  have hu0 : 0 < u := by linarith [abs_nonneg c.re]
  have har : a.re + 1 ≤ u := by linarith [le_abs_self a₀.re, le_abs_self ρ]
  have hGc := Real.Gamma_pos_of_pos (show 0 < u + c.re by linarith [neg_abs_le c.re])
  have hA : ‖(Complex.Gamma (a - u))⁻¹‖ ≤ Real.Gamma (u + (1 - α)) * Ea / π := by
    have h := norm_recip_Gamma_le_reflect (z := a - u) (by simp; linarith)
    refine h.trans ?_
    have hre : 0 < (1 - (a - u)).re := by simp; linarith
    have h' := Complex.norm_Gamma_le_Gamma_re hre
    simp only [sub_re, one_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h' ⊢
    have hmono : Real.Gamma (1 - (a.re - u)) ≤ Real.Gamma (u + (1 - α)) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.2 (by linarith))
        (mem_Ici.2 (by linarith)) (by linarith)
    have hE : Real.exp (π * |a.im|) ≤ Ea :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left him Real.pi_pos.le)
    have hm := h'.trans hmono
    have hG0 : 0 ≤ Real.Gamma (u + (1 - α)) := (norm_nonneg _).trans hm
    gcongr
  have hB : ‖(Complex.Gamma (b - u))⁻¹‖ ≤ ‖Complex.Gamma (u + (1 - b))‖ * Eb / π := by
    have h := norm_recip_Gamma_le_reflect (z := b - u) (by simp; linarith [le_abs_self b.re])
    rw [show (1 : ℂ) - (b - u) = u + (1 - b) by ring] at h
    simpa using h
  have hC : ‖(Complex.Gamma (c + u))⁻¹‖ ≤ Pc / Real.Gamma (u + c.re) := by
    have h := norm_recip_Gamma_le_of_re (z := c + u) (Y := |c.im|)
      (by simp; linarith [neg_abs_le c.re]) (by simp)
    simpa [add_comm] using h
  have hD : ‖(Complex.Gamma (d + u))⁻¹‖ = ‖Complex.Gamma (u + d)‖⁻¹ := by
    rw [norm_inv, add_comm]
  have hq3 : Real.Gamma (u + (1 - α)) * (Real.Gamma (u + c.re))⁻¹ ≤ K3 * u ^ (1 - α - c.re) :=
    mul_recip_le_of_le_mul (by positivity) hGc.le (h3 u huT3)
  have hq4 : ‖Complex.Gamma (u + (1 - b))‖ * ‖Complex.Gamma (u + d)‖⁻¹ ≤
      K4 * u ^ (1 - b - d).re :=
    mul_recip_le_of_le_mul (by positivity) (norm_nonneg _) (h4 u huT4)
  have hexp : u ^ (1 - α - c.re) * u ^ (1 - b - d).re =
      u ^ (2 - (a₀.re - ρ) - (b + c + d).re) := by
    rw [← Real.rpow_add hu0]; congr 1; simp [hα]; ring
  have hGa : 0 ≤ Real.Gamma (u + (1 - α)) :=
    (Real.Gamma_pos_of_pos (by linarith)).le
  rw [norm_ramanujanIntegrand, hD]
  calc ‖(Complex.Gamma (c + u))⁻¹‖ * ‖Complex.Gamma (u + d)‖⁻¹ * ‖(Complex.Gamma (a - u))⁻¹‖ *
        ‖(Complex.Gamma (b - u))⁻¹‖
      ≤ (Pc / Real.Gamma (u + c.re)) * ‖Complex.Gamma (u + d)‖⁻¹ *
          (Real.Gamma (u + (1 - α)) * Ea / π) *
          (‖Complex.Gamma (u + (1 - b))‖ * Eb / π) := by gcongr
    _ = Pc * Ea * Eb / π ^ 2 *
          (Real.Gamma (u + (1 - α)) * (Real.Gamma (u + c.re))⁻¹) *
          (‖Complex.Gamma (u + (1 - b))‖ * ‖Complex.Gamma (u + d)‖⁻¹) := by
        field_simp
    _ ≤ Pc * Ea * Eb / π ^ 2 * (K3 * u ^ (1 - α - c.re)) * (K4 * u ^ (1 - b - d).re) := by
        gcongr
    _ = Pc * Ea * Eb / π ^ 2 * K3 * K4 * u ^ (2 - (a₀.re - ρ) - (b + c + d).re) := by
        rw [← hexp]; ring

/-- Ramanujan's integrand is jointly continuous in `(a, t)`. -/
theorem continuous_ramanujanIntegrand_uncurry (b c d : ℂ) :
    Continuous fun p : ℂ × ℝ => ramanujanIntegrand p.1 b c d p.2 := by
  have hg : Continuous fun s : ℂ =>
      (Complex.Gamma s)⁻¹ := Complex.differentiable_one_div_Gamma.continuous
  have e : (fun p : ℂ × ℝ => ramanujanIntegrand p.1 b c d p.2) = fun p : ℂ × ℝ =>
      (Complex.Gamma (p.1 + p.2))⁻¹ * (Complex.Gamma (b + p.2))⁻¹ *
        (Complex.Gamma (c - p.2))⁻¹ * (Complex.Gamma (d - p.2))⁻¹ := by
    funext p; simp only [ramanujanIntegrand, one_div, mul_inv]
  rw [e]
  have h1 := hg.comp (by fun_prop : Continuous fun p : ℂ × ℝ => p.1 + (p.2 : ℂ))
  have h2 := hg.comp (by fun_prop : Continuous fun p : ℂ × ℝ => b + (p.2 : ℂ))
  have h3 := hg.comp (by fun_prop : Continuous fun p : ℂ × ℝ => c - (p.2 : ℂ))
  have h4 := hg.comp (by fun_prop : Continuous fun p : ℂ × ℝ => d - (p.2 : ℂ))
  exact ((h1.mul h2).mul h3).mul h4

/-- Ramanujan's integrand factors as `1/Γ(a + t)` times the reciprocal of the remaining three Gamma
factors. -/
theorem ramanujanIntegrand_eq_mul (a b c d : ℂ) (t : ℝ) :
    ramanujanIntegrand a b c d t = (Complex.Gamma (a + t))⁻¹ *
      (1 / (Complex.Gamma (b + t) * Complex.Gamma (c - t) * Complex.Gamma (d - t))) := by
  simp only [ramanujanIntegrand, one_div, mul_inv]; ring

/-- **Ramanujan's integral is holomorphic in `a`** on the half-plane `re(a+b+c+d) > 3`. -/
theorem differentiableOn_integral_ramanujanIntegrand (b c d : ℂ) :
    DifferentiableOn ℂ (fun a : ℂ => ∫ t : ℝ, ramanujanIntegrand a b c d t)
      {a | 3 < (a + b + c + d).re} := by
  intro a₀ ha₀
  change 3 < (a₀ + b + c + d).re at ha₀
  set r : ℝ := ((a₀ + b + c + d).re - 3) / 8 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set ρ : ℝ := 2 * r with hρ
  obtain ⟨Kp, Tp, hKp, hTp, hp⟩ := right_tail a₀ b c d ρ
  obtain ⟨Km, Tm, hKm, hTm, hm⟩ := left_tail a₀ b c d ρ
  set e : ℝ := 2 - (a₀.re - ρ) - (b + c + d).re with he_def
  have he : e < -1 := by
    have : (a₀ + b + c + d).re = a₀.re + (b + c + d).re := by simp; ring
    rw [he_def, hρ]; linarith
  set T : ℝ := max Tp Tm with hT
  have hT0 : 0 < T := lt_max_of_lt_left hTp
  -- the compact middle part
  obtain ⟨K₀', hK₀'⟩ := (((isCompact_closedBall a₀ ρ).prod
    isCompact_Icc).exists_bound_of_continuousOn
    (continuous_ramanujanIntegrand_uncurry b c d).continuousOn :
    ∃ K, ∀ p ∈ Metric.closedBall a₀ ρ ×ˢ Icc (-T) T, ‖ramanujanIntegrand p.1 b c d p.2‖ ≤ K)
  set K₀ := max K₀' 0
  set φ : ℝ → ℝ := (Ici T).indicator fun t => t ^ e with hφ
  have hφi : Integrable φ := by
    rw [hφ, integrable_indicator_iff measurableSet_Ici]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 (integrableOn_Ioi_rpow_of_lt he hT0)
  have hφn : Integrable fun t => φ (-t) := hφi.comp_neg
  have hχ : Integrable ((Icc (-T) T).indicator fun _ : ℝ => K₀) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp) (by simp)
  set M : ℝ → ℝ := fun t => Kp * φ t + Km * φ (-t) + (Icc (-T) T).indicator (fun _ => K₀) t
  have hM : Integrable M := ((hφi.const_mul Kp).add (hφn.const_mul Km)).add hχ
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => by
    rw [hφ]; by_cases ht : t ∈ Ici T
    · rw [indicator_of_mem ht]; exact Real.rpow_nonneg (hT0.le.trans ht) _
    · rw [indicator_of_notMem ht]
  have hχ0 : ∀ t, 0 ≤ (Icc (-T) T).indicator (fun _ : ℝ => K₀) t := fun t => by
    by_cases ht : t ∈ Icc (-T) T
    · rw [indicator_of_mem ht]; exact le_max_right _ _
    · rw [indicator_of_notMem ht]
  have hbound : ∀ a ∈ Metric.closedBall a₀ (2 * r), ∀ t : ℝ,
      ‖(Complex.Gamma (a + t))⁻¹ *
        (1 / (Complex.Gamma (b + t) * Complex.Gamma (c - t) * Complex.Gamma (d - t)))‖ ≤ M t := by
    intro a ha t
    rw [← ramanujanIntegrand_eq_mul]
    have h1 := hφ0 t
    have h2 := hφ0 (-t)
    have h3 := hχ0 t
    by_cases htp : T ≤ t
    · have hb := hp a ha t (le_trans (le_max_left _ _) htp)
      have : φ t = t ^ e := by rw [hφ, indicator_of_mem (mem_Ici.2 htp)]
      simp only [M]
      nlinarith
    by_cases htm : t ≤ -T
    · have hb := hm a ha (-t) (le_trans (le_max_right _ _) (by linarith))
      rw [← ramanujanIntegrand_neg, neg_neg] at hb
      have : φ (-t) = (-t) ^ e := by rw [hφ, indicator_of_mem (mem_Ici.2 (by linarith))]
      simp only [M]
      nlinarith
    · push Not at htp htm
      have hmem : t ∈ Icc (-T) T := ⟨htm.le, htp.le⟩
      have hb := hK₀' (a, t) ⟨ha, hmem⟩
      have : (Icc (-T) T).indicator (fun _ : ℝ => K₀) t = K₀ := indicator_of_mem hmem _
      simp only [M]
      have : K₀' ≤ K₀ := le_max_left _ _
      nlinarith [mul_nonneg hKp h1, mul_nonneg hKm h2]
  have hG : Continuous fun t : ℝ =>
      1 / (Complex.Gamma (b + t) * Complex.Gamma (c - t) * Complex.Gamma (d - t)) := by
    have hg : Continuous fun s : ℂ =>
        (Complex.Gamma s)⁻¹ := Complex.differentiable_one_div_Gamma.continuous
    have e : (fun t : ℝ => 1 / (Complex.Gamma (b + t) * Complex.Gamma (c - t) *
        Complex.Gamma (d - t))) = fun t : ℝ => (Complex.Gamma (b + t))⁻¹ *
          (Complex.Gamma (c - t))⁻¹ * (Complex.Gamma (d - t))⁻¹ := by
      funext t; simp only [one_div, mul_inv]
    rw [e]
    exact ((hg.comp (by fun_prop)).mul (hg.comp (by fun_prop))).mul (hg.comp (by fun_prop))
  have key := differentiableAt_integral_recip_Gamma_mul hG hr0 hM hbound
  have e2 : (fun a : ℂ => ∫ t : ℝ, ramanujanIntegrand a b c d t) = fun a : ℂ =>
      ∫ t : ℝ, (Complex.Gamma (a + t))⁻¹ *
        (1 / (Complex.Gamma (b + t) * Complex.Gamma (c - t) * Complex.Gamma (d - t))) := by
    funext a; congr 1; funext t; exact ramanujanIntegrand_eq_mul a b c d t
  rw [e2]
  exact key.differentiableWithinAt

/-- `cos^α` is a.e.-strongly measurable. -/
theorem measurable_cos_rpow (α : ℝ) : Measurable fun x : ℝ => ((Real.cos x ^ α : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp (Real.continuous_cos.measurable.pow_const α)

/-- The integral `∫_{-π/2}^{π/2} cos^α x · e^{iζx} dx` is entire in `ζ`. -/
theorem differentiable_integral_cos_rpow_mul_exp {α : ℝ} (hα : -1 < α) :
    Differentiable ℂ fun ζ : ℂ => ∫ x in (-(π / 2))..(π / 2),
      ((Real.cos x ^ α : ℝ) : ℂ) * Complex.exp (ζ * x * I) := by
  intro ζ₀
  set w : ℝ → ℂ := fun x => ((Real.cos x ^ α : ℝ) : ℂ)
  have hw : IntervalIntegrable (fun x => Real.cos x ^ α) volume (-(π / 2)) (π / 2) :=
    intervalIntegrable_cos_rpow' hα
  set F : ℂ → ℝ → ℂ := fun ζ x => w x * Complex.exp (ζ * x * I) with hF
  set F' : ℂ → ℝ → ℂ := fun ζ x => w x * ((x * I) * Complex.exp (ζ * x * I)) with hF'
  set C : ℝ := π / 2 * Real.exp ((‖ζ₀‖ + 1) * (π / 2))
  have hle : -(π / 2) ≤ π / 2 := by linarith [Real.pi_pos]
  have hexp : ∀ ζ ∈ Metric.ball ζ₀ 1, ∀ x ∈ Ι (-(π / 2)) (π / 2),
      ‖Complex.exp (ζ * x * I)‖ ≤ Real.exp ((‖ζ₀‖ + 1) * (π / 2)) := by
    intro ζ hζ x hx
    rw [uIoc_of_le hle] at hx
    rw [norm_exp]
    apply Real.exp_le_exp.2
    have hz : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hζ
      linarith [norm_le_norm_add_norm_sub' ζ ζ₀]
    have hxa : |x| ≤ π / 2 := abs_le.2 ⟨hx.1.le, hx.2⟩
    have : (ζ * x * I).re = -(ζ.im * x) := by simp
    rw [this]
    calc -(ζ.im * x) ≤ |ζ.im * x| := neg_le_abs _
      _ = |ζ.im| * |x| := abs_mul _ _
      _ ≤ (‖ζ₀‖ + 1) * (π / 2) :=
          mul_le_mul ((abs_im_le_norm ζ).trans hz) hxa (abs_nonneg _) (by positivity)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := F') (bound := fun x => C * Real.cos x ^ α) (Metric.ball_mem_nhds ζ₀ one_pos)
    (Eventually.of_forall fun ζ => ((measurable_cos_rpow α).mul (by fun_prop :
      Measurable fun x : ℝ => Complex.exp (ζ * x * I))).aestronglyMeasurable)
    (by
      refine (IntervalIntegrable.ofReal (𝕜 := ℂ) hw).mul_continuousOn ?_
      exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (ζ₀ * x * I)).continuousOn)
    (((measurable_cos_rpow α).mul (by fun_prop : Measurable fun x : ℝ =>
      ((x : ℂ) * I) * Complex.exp (ζ₀ * x * I))).aestronglyMeasurable)
    (Eventually.of_forall fun x hx ζ hζ => by
      simp only [hF', norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
      have h1 := hexp ζ hζ x hx
      rw [uIoc_of_le hle] at hx
      have hxa : |x| ≤ π / 2 := abs_le.2 ⟨hx.1.le, hx.2⟩
      have hc : 0 ≤ Real.cos x ^ α := Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨hx.1.le, hx.2⟩) _
      have hwx : ‖w x‖ = Real.cos x ^ α := by
        simp only [w, norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
      rw [hwx]
      calc Real.cos x ^ α * (|x| * ‖Complex.exp (ζ * x * I)‖)
          ≤ Real.cos x ^ α * (π / 2 * Real.exp ((‖ζ₀‖ + 1) * (π / 2))) := by gcongr
        _ = C * Real.cos x ^ α := by ring)
    (hw.const_mul C)
    (Eventually.of_forall fun x _ ζ _ => by
      have h := (((hasDerivAt_id ζ).mul_const ((x : ℂ) * I)).cexp).const_mul (w x)
      simpa [hF, hF', mul_assoc, mul_comm, mul_left_comm] using h)
  exact key.2.differentiableAt

/-- The Cauchy-type integral `∫_{-π/2}^{π/2} cos^α x e^{iζx} dx` for all complex `ζ`. -/
theorem integral_cos_rpow_mul_cexp {α : ℝ} (hα : -1 < α) (ζ : ℂ) :
    ∫ x in (-(π / 2))..(π / 2), ((Real.cos x ^ α : ℝ) : ℂ) * Complex.exp (ζ * x * I) =
      ((π * Real.Gamma (α + 1) / 2 ^ α : ℝ) : ℂ) *
        ((Complex.Gamma (1 + α / 2 + ζ / 2))⁻¹ * (Complex.Gamma (1 + α / 2 - ζ / 2))⁻¹) := by
  have hL := differentiable_integral_cos_rpow_mul_exp hα
  have hR : Differentiable ℂ fun ζ : ℂ => ((π * Real.Gamma (α + 1) / 2 ^ α : ℝ) : ℂ) *
      ((Complex.Gamma (1 + α / 2 + ζ / 2))⁻¹ * (Complex.Gamma (1 + α / 2 - ζ / 2))⁻¹) := by
    have hg := Complex.differentiable_one_div_Gamma
    exact ((hg.comp (by fun_prop)).mul (hg.comp (by fun_prop))).const_mul _
  refine (AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 0)
    (hL.differentiableOn.analyticOnNhd isOpen_univ)
    (hR.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ 0) ?_
    (mem_univ ζ))
  have hev : ∀ᶠ b : ℝ in 𝓝[≠] 0,
      (∫ x in (-(π / 2))..(π / 2), ((Real.cos x ^ α : ℝ) : ℂ) * Complex.exp ((b : ℂ) * x * I)) =
      ((π * Real.Gamma (α + 1) / 2 ^ α : ℝ) : ℂ) *
        ((Complex.Gamma (1 + α / 2 + (b : ℂ) / 2))⁻¹ *
          (Complex.Gamma (1 + α / 2 - (b : ℂ) / 2))⁻¹) := by
    have hnhd : ∀ᶠ b : ℝ in 𝓝 0, |b| < α + 2 := by
      have : Metric.ball (0 : ℝ) (α + 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by linarith)
      filter_upwards [this] with b hb
      simpa [Metric.mem_ball, Real.dist_eq] using hb
    filter_upwards [nhdsWithin_le_nhds hnhd] with b hb
    have h1 := integral_cos_rpow_mul_exp hα b
    have h2 := integral_cos_rpow_mul_cos (a := α + 1) (b := b) (by linarith) (by linarith)
    simp only [show α + 1 - 1 = α by ring] at h2
    have e1 : ∀ x : ℝ, Complex.exp ((b : ℂ) * x * I) = Complex.exp (↑(b * x) * I) := by
      intro x; push_cast; ring_nf
    simp_rw [e1, h1, h2]
    have g1 : 0 < Real.Gamma ((α + 1 + b + 1) / 2) := Real.Gamma_pos_of_pos (by
      linarith [neg_abs_le b])
    have g2 : 0 < Real.Gamma ((α + 1 - b + 1) / 2) := Real.Gamma_pos_of_pos (by
      linarith [le_abs_self b])
    have c1 : Complex.Gamma (1 + α / 2 + (b : ℂ) / 2) = Real.Gamma ((α + 1 + b + 1) / 2) := by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
    have c2 : Complex.Gamma (1 + α / 2 - (b : ℂ) / 2) = Real.Gamma ((α + 1 - b + 1) / 2) := by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
    rw [c1, c2, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    field_simp
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using Complex.tendsto_ofReal_nhdsNE 0
  exact ht.frequently hev.frequently

/-- Integrability on `ℝ` from continuity and `O(|t|^e)` tails with `e < -1`. -/
theorem integrable_of_tails {f : ℝ → ℂ} (hf : Continuous f) {K T e : ℝ} (hT : 0 < T)
    (he : e < -1) (hp : ∀ t : ℝ, T ≤ t → ‖f t‖ ≤ K * t ^ e)
    (hm : ∀ t : ℝ, T ≤ t → ‖f (-t)‖ ≤ K * t ^ e) : Integrable f := by
  set φ : ℝ → ℝ := (Ici T).indicator fun t => K * t ^ e with hφ
  have hφi : Integrable φ := by
    rw [hφ, integrable_indicator_iff measurableSet_Ici]
    exact ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2
      (integrableOn_Ioi_rpow_of_lt he hT)).const_mul K
  have h1 : IntegrableOn f (Ici T) := by
    refine Integrable.mono' (hφi.integrableOn) hf.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
    rw [hφ, indicator_of_mem ht]; exact hp t ht
  have h2 : IntegrableOn f (Iic (-T)) := by
    refine Integrable.mono' ((hφi.comp_neg).integrableOn) hf.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : -t ∈ Ici T := by simp at ht ⊢; linarith
    rw [hφ, indicator_of_mem ht']
    simpa using hm (-t) ht'
  have h3 : IntegrableOn f (Icc (-T) T) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hU : Iic (-T) ∪ Icc (-T) T ∪ Ici T = univ := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases h : t ≤ -T
    · exact Or.inl (Or.inl h)
    · by_cases h' : T ≤ t
      · exact Or.inr h'
      · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  rw [← integrableOn_univ, ← hU]
  exact (h2.union h3).union h1

/-- The two-factor product `1/(Γ(b+x)Γ(d-x))` is integrable when `re(b+d) > 2`. -/
theorem integrable_recip_Gamma_mul_recip_Gamma {b d : ℂ} (h : 2 < (b + d).re) :
    Integrable fun x : ℝ => (Complex.Gamma (b + x))⁻¹ * (Complex.Gamma (d - x))⁻¹ := by
  have hg : Continuous fun s : ℂ =>
      (Complex.Gamma s)⁻¹ := Complex.differentiable_one_div_Gamma.continuous
  obtain ⟨K1, T1, hK1, hT1, h1⟩ := exists_norm_Gamma_ratio_le (1 - d) b
  obtain ⟨K2, T2, hK2, hT2, h2⟩ := exists_norm_Gamma_ratio_le (1 - b) d
  set e : ℝ := 1 - (b + d).re
  have he : e < -1 := by simp only [e]; linarith
  set Eb := Real.exp (π * |b.im|)
  set Ed := Real.exp (π * |d.im|)
  refine integrable_of_tails ((hg.comp (by fun_prop)).mul (hg.comp (by fun_prop)))
    (K := K1 * Ed / π + K2 * Eb / π) (T := max (max T1 T2) (max (|b.re| + 1) (|d.re| + 1)))
    (by positivity) he ?_ ?_
  · intro t ht
    have htT : T1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have htd : |d.re| + 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
    have ht0 : 0 < t := by linarith [abs_nonneg d.re]
    have hD := norm_recip_Gamma_le_reflect (z := d - t) (by simp; linarith [le_abs_self d.re])
    rw [show (1 : ℂ) - (d - t) = t + (1 - d) by ring] at hD
    simp only [sub_im, ofReal_im, sub_zero] at hD
    have hq := mul_recip_le_of_le_mul (by positivity) (norm_nonneg _) (h1 t htT)
    have hexp : (1 - d - b).re = e := by simp [e]; ring
    rw [hexp] at hq
    rw [norm_mul, norm_inv, add_comm b]
    calc ‖Complex.Gamma (t + b)‖⁻¹ * ‖(Complex.Gamma (d - t))⁻¹‖
        ≤ ‖Complex.Gamma (t + b)‖⁻¹ * (‖Complex.Gamma (t + (1 - d))‖ * Ed / π) := by gcongr
      _ = Ed / π * (‖Complex.Gamma (t + (1 - d))‖ * ‖Complex.Gamma (t + b)‖⁻¹) := by ring
      _ ≤ Ed / π * (K1 * t ^ e) := by gcongr
      _ ≤ (K1 * Ed / π + K2 * Eb / π) * t ^ e := by
          have : 0 ≤ K2 * Eb / π * t ^ e := by positivity
          have e1 : Ed / π * (K1 * t ^ e) = K1 * Ed / π * t ^ e := by ring
          rw [add_mul]; linarith
  · intro u hu
    have huT : T2 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
    have hub : |b.re| + 1 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
    have hu0 : 0 < u := by linarith [abs_nonneg b.re]
    have hB := norm_recip_Gamma_le_reflect (z := b - u) (by simp; linarith [le_abs_self b.re])
    rw [show (1 : ℂ) - (b - u) = u + (1 - b) by ring] at hB
    simp only [sub_im, ofReal_im, sub_zero] at hB
    have hq := mul_recip_le_of_le_mul (by positivity) (norm_nonneg _) (h2 u huT)
    have hexp : (1 - b - d).re = e := by simp [e]; ring
    rw [hexp] at hq
    simp only [ofReal_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    rw [norm_mul, norm_inv (Complex.Gamma (d + u)), add_comm d]
    calc ‖(Complex.Gamma (b - u))⁻¹‖ * ‖Complex.Gamma (u + d)‖⁻¹
        ≤ (‖Complex.Gamma (u + (1 - b))‖ * Eb / π) * ‖Complex.Gamma (u + d)‖⁻¹ := by gcongr
      _ = Eb / π * (‖Complex.Gamma (u + (1 - b))‖ * ‖Complex.Gamma (u + d)‖⁻¹) := by ring
      _ ≤ Eb / π * (K2 * u ^ e) := by gcongr
      _ ≤ (K1 * Ed / π + K2 * Eb / π) * u ^ e := by
          have : 0 ≤ K1 * Ed / π * u ^ e := by positivity
          have e1 : Eb / π * (K2 * u ^ e) = K2 * Eb / π * u ^ e := by ring
          rw [add_mul]; linarith

end RamanujanIntegral
end Ramanujan
end DLMF.Gamma
end
end
