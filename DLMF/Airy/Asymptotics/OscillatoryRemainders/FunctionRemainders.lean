/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Asymptotics.SectorRemainders
public import DLMF.Airy.Asymptotics.OscillatoryForms
public import DLMF.Airy.StieltjesForm
import DLMF.Airy.Asymptotics.RealRemainders
import DLMF.Airy.Asymptotics.BinomialRemainders
import DLMFMathlib.Analysis.Asymptotics.StieltjesRemainder
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMF.Airy.Basic.Properties

/-!
# Ray integrals and signed oscillatory Airy remainders

Nonnegative Stieltjes weights express the Airy ray remainders as damped
multiples of the first neglected terms. Even and odd decompositions give
signed bounds on the negative real axis (DLMF §9.7(iii)).

## Main results

* `DerivativeRemainders.ray_ratio`.
* `DerivativeRemainders.ai_ratio`.
* `DerivativeRemainders.oscillatory_even`.
* `DerivativeRemainders.oscillatory_odd`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent
open scoped Real Topology Interval

namespace DLMF.Airy

/-! ### Signed bounds for the oscillatory subseries on the negative axis (DLMF §9.7(iii))

On the rays `arg w = ±π/3` the Stieltjes ray of the normalized `Ai` (σ = 1/6 form) and of the
normalized `Ai'` (kernel `t^{1/6}(1+t)^{1/6}`, whose binomial remainder is again a Stieltjes
transform with a nonnegative weight) is `θ = ∓π/2`, where `Re (1 + s e^{iθ})⁻¹ ∈ [0, 1]`. Hence the
remainder after `M` terms is `(A + iB)` times the first neglected term with `0 ≤ A ≤ 1`
(`DerivativeRemainders.ray_ratio`). The even and odd parts `(F₊ ± F₋)/2`, `(F₊ - F₋)/(2i)` of the
normalized function at `x e^{±iπ/3}` are the real components of 9.7.9–9.7.12
(`DerivativeRemainders.comp_false`, `DerivativeRemainders.comp_true`); their truncation errors are
real and equal to `Ā` times the first neglected term, which gives the bound together with its sign.
Helpers live in the namespace `DLMF.Airy.DerivativeRemainders`. -/
/-- Estimate under the stated parameter and domain assumptions: `0 ≤ ((1 + (s : ℂ) * exp (θ *
I))⁻¹).re ∧ ((1 + (s : ℂ) * exp (θ * I))⁻¹).re ≤ 1`. -/
theorem DerivativeRemainders.re_inv_mem {θ : ℝ} (hθ : 0 ≤ Real.cos θ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ ((1 + (s : ℂ) * exp (θ * I))⁻¹).re ∧ ((1 + (s : ℂ) * exp (θ * I))⁻¹).re ≤ 1 := by
  set w := 1 + (s : ℂ) * exp (θ * I) with hw
  have hre : w.re = 1 + s * Real.cos θ := by simp [hw, exp_ofReal_mul_I_re]
  have h1 : 1 ≤ w.re := by rw [hre]; nlinarith
  have hns : 0 < normSq w := by rw [normSq_apply]; nlinarith [mul_self_nonneg w.im]
  rw [inv_re]
  refine ⟨div_nonneg (by linarith) hns.le, (div_le_one hns).mpr ?_⟩
  rw [normSq_apply]; nlinarith [mul_self_nonneg w.im]

/-- `‖(1 + s e^{iθ})⁻¹‖ ≤ 1` when `cos θ ≥ 0` and `s ≥ 0`. -/
theorem DerivativeRemainders.norm_inv_le {θ : ℝ} (hθ : 0 ≤ Real.cos θ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(1 + (s : ℂ) * exp (θ * I))⁻¹‖ ≤ 1 := by
  rw [norm_inv]; exact inv_le_one_of_one_le₀ (Complex.one_le_norm_one_add_ofReal_mul_exp hs hθ)

/-- `1 + (r e^{iθ}) τ = 1 + (r τ) e^{iθ}`. -/
theorem DerivativeRemainders.one_add_eq (θ r τ : ℝ) :
    1 + ((r : ℂ) * exp (θ * I)) * τ = 1 + ((r * τ : ℝ) : ℂ) * exp (θ * I) := by
  push_cast; ring

/-- For integrable real `g` on `(0,1)` and `cos θ ≥ 0`, `g(τ)/(1 + r e^{iθ} τ)` is integrable. -/
theorem DerivativeRemainders.integrableOn_inner {g : ℝ → ℝ} (hgm : Measurable g)
    (hgi : IntegrableOn g (Ioo 0 1))
    {θ : ℝ} (hcos : 0 ≤ Real.cos θ) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun τ : ℝ => (g τ : ℂ) * (1 + ((r : ℂ) * exp (θ * I)) * τ)⁻¹) (Ioo 0 1) := by
  refine Integrable.mono' hgi.norm ?_ ?_
  · exact (by fun_prop : Measurable fun τ : ℝ =>
      (g τ : ℂ) * (1 + ((r : ℂ) * exp (θ * I)) * τ)⁻¹).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun τ hτ => ?_)
    rw [norm_mul, Complex.norm_real, DerivativeRemainders.one_add_eq]
    calc ‖g τ‖ * ‖(1 + ((r * τ : ℝ) : ℂ) * exp (θ * I))⁻¹‖ ≤ ‖g τ‖ * 1 :=
          mul_le_mul_of_nonneg_left (DerivativeRemainders.norm_inv_le hcos (mul_nonneg hr hτ.1.le))
            (norm_nonneg _)
      _ = ‖g τ‖ := mul_one _

/-- For a nonnegative integrable weight `g` on `(0,1)`, `cos θ ≥ 0` and `r ≥ 0`, the inner
Stieltjes integral `q(r) = ∫₀¹ g(τ)/(1 + r e^{iθ} τ) dτ` has `‖q(r)‖ ≤ ∫ g` and
`0 ≤ Re q(r) ≤ ∫ g`. -/
private lemma DerivativeRemainders.inner_bounds {g : ℝ → ℝ} (hgm : Measurable g)
    (hg0 : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 ≤ g τ) (hgi : IntegrableOn g (Ioo 0 1)) {θ : ℝ}
    (hcos : 0 ≤ Real.cos θ) {r : ℝ} (hr : 0 ≤ r) :
    ‖∫ τ in Ioo (0 : ℝ) 1, (g τ : ℂ) * (1 + ((r : ℂ) * exp (θ * I)) * τ)⁻¹‖ ≤
        ∫ τ in Ioo (0 : ℝ) 1, g τ ∧
      0 ≤ (∫ τ in Ioo (0 : ℝ) 1, (g τ : ℂ) * (1 + ((r : ℂ) * exp (θ * I)) * τ)⁻¹).re ∧
      (∫ τ in Ioo (0 : ℝ) 1, (g τ : ℂ) * (1 + ((r : ℂ) * exp (θ * I)) * τ)⁻¹).re ≤
        ∫ τ in Ioo (0 : ℝ) 1, g τ := by
  refine ⟨?_, ?_⟩
  · refine (norm_integral_le_of_norm_le hgi ?_).trans le_rfl
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun τ hτ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg0 τ hτ),
        DerivativeRemainders.one_add_eq]
    calc g τ * ‖(1 + ((r * τ : ℝ) : ℂ) * exp (θ * I))⁻¹‖ ≤ g τ * 1 :=
          mul_le_mul_of_nonneg_left (DerivativeRemainders.norm_inv_le hcos (mul_nonneg hr hτ.1.le))
            (hg0 τ hτ)
      _ = g τ := mul_one _
  have hi := DerivativeRemainders.integrableOn_inner hgm hgi hcos hr
  have he : (∫ τ in Ioo (0 : ℝ) 1, (g τ : ℂ) * (1 + ((r : ℂ) * exp (θ * I)) * τ)⁻¹).re =
      ∫ τ in Ioo (0 : ℝ) 1, g τ * ((1 + ((r * τ : ℝ) : ℂ) * exp (θ * I))⁻¹).re := by
    rw [← RCLike.re_to_complex, ← integral_re hi]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ => ?_
    simp only [RCLike.re_to_complex]
    rw [DerivativeRemainders.one_add_eq, re_ofReal_mul]
  rw [he]
  have hi' : IntegrableOn (fun τ => g τ * ((1 + ((r * τ : ℝ) : ℂ) * exp (θ * I))⁻¹).re)
      (Ioo 0 1) := by
    refine (hi.re).congr_fun (fun τ _ => ?_) measurableSet_Ioo
    simp only [RCLike.re_to_complex]
    rw [DerivativeRemainders.one_add_eq, re_ofReal_mul]
  constructor
  · exact setIntegral_nonneg measurableSet_Ioo fun τ hτ =>
      mul_nonneg (hg0 τ hτ) (DerivativeRemainders.re_inv_mem hcos (mul_nonneg hr hτ.1.le)).1
  · refine setIntegral_mono_on hi' hgi measurableSet_Ioo fun τ hτ => ?_
    calc g τ * ((1 + ((r * τ : ℝ) : ℂ) * exp (θ * I))⁻¹).re ≤ g τ * 1 :=
          mul_le_mul_of_nonneg_left (DerivativeRemainders.re_inv_mem hcos (mul_nonneg hr hτ.1.le)).2
            (hg0 τ hτ)
      _ = g τ := mul_one _

/-- **The ray remainder as a damped multiple of the first neglected term.** For `cos θ ≥ 0` and a
nonnegative weight `g` on `(0,1)`, the ray Stieltjes integral equals `(A + iB)` times its value
with the Stieltjes denominator replaced by `1`, with `0 ≤ A ≤ 1`. -/
theorem DerivativeRemainders.ray_ratio {b W θ : ℝ} (hb : 0 < b) (hW : 0 < W) (hθ : |θ| < π)
    (hcos : 0 ≤ Real.cos θ) (N : ℕ) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg0 : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 ≤ g τ) (hgi : IntegrableOn g (Ioo 0 1)) :
    ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 1 ∧
      ∫ r in Ioi (0 : ℝ), Complex.exp (-(W * r)) * (((r : ℂ) * exp (θ * I)) ^ ((b : ℂ) - 1) *
        ((-((r : ℂ) * exp (θ * I))) ^ N * ∫ τ in Ioo (0 : ℝ) 1,
          (g τ : ℂ) * (1 + ((r : ℂ) * exp (θ * I)) * τ)⁻¹)) =
      (A + B * I) * ((((-1) ^ N * ∫ τ in Ioo (0 : ℝ) 1, g τ : ℝ) : ℂ) *
        exp (θ * I * ((b : ℂ) - 1 + N)) * (Gamma ((b : ℂ) + N) * (W : ℂ) ^ (-((b : ℂ) + N)))) := by
  set q : ℝ → ℂ := fun r => ∫ τ in Ioo (0 : ℝ) 1,
    (g τ : ℂ) * (1 + ((r : ℂ) * exp (θ * I)) * τ)⁻¹ with hq
  set C : ℝ := ∫ τ in Ioo (0 : ℝ) 1, g τ with hC
  set ρ : ℝ → ℝ := fun r => r ^ ((b + N) - 1) * Real.exp (-(W * r)) with hρ
  set ph : ℂ := exp (θ * I * ((b : ℂ) - 1 + N)) with hph
  set K : ℝ := Real.Gamma (b + N) * W ^ (-(b + N)) with hK
  have hbN : 0 < b + N := by positivity
  have hKpos : 0 < K := mul_pos (Real.Gamma_pos_of_pos hbN) (Real.rpow_pos_of_pos hW _)
  have hKc : Gamma ((b : ℂ) + N) * (W : ℂ) ^ (-((b : ℂ) + N)) = (K : ℂ) := by
    have hg : Gamma ((b : ℂ) + N) = ((Real.Gamma (b + N) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    have hw : (W : ℂ) ^ (-((b : ℂ) + N)) = ((W ^ (-(b + N)) : ℝ) : ℂ) := by
      rw [ofReal_cpow hW.le]; push_cast; rfl
    rw [hg, hw, hK]; push_cast; ring
  rw [hKc]
  have hC0 : 0 ≤ C := setIntegral_nonneg measurableSet_Ioo hg0
  -- pointwise form
  have hpt : ∀ r ∈ Ioi (0 : ℝ), Complex.exp (-(W * r)) * (((r : ℂ) * exp (θ * I)) ^ ((b : ℂ) - 1) *
      ((-((r : ℂ) * exp (θ * I))) ^ N * q r)) = ((-1) ^ N * ph) * ((ρ r : ℂ) * q r) := by
    intro r hr
    have h := StieltjesBounds.term_eq (b := b) (W := W) hθ N hr
    rw [neg_pow ((r : ℂ) * exp (θ * I)) N]
    rw [show Complex.exp (-(W * r)) * (((r : ℂ) * exp (θ * I)) ^ ((b : ℂ) - 1) *
      ((-1) ^ N * ((r : ℂ) * exp (θ * I)) ^ N * q r)) = (-1) ^ N * q r *
      (Complex.exp (-(W * r)) * (((r : ℂ) * exp (θ * I)) ^ ((b : ℂ) - 1) *
      ((r : ℂ) * exp (θ * I)) ^ N)) by ring, h, hρ, hph]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  -- bounds on q
  have hqn : ∀ r : ℝ, 0 ≤ r → ‖q r‖ ≤ C := fun r hr =>
    (DerivativeRemainders.inner_bounds hgm hg0 hgi hcos hr).1
  have hqre : ∀ r : ℝ, 0 ≤ r → 0 ≤ (q r).re ∧ (q r).re ≤ C := fun r hr =>
    (DerivativeRemainders.inner_bounds hgm hg0 hgi hcos hr).2
  -- integrability of ρ q
  have hρi : IntegrableOn ρ (Ioi 0) := StieltjesRemainder.integrableOn_rpow_exp (by linarith) hW
  have hqm : AEStronglyMeasurable q (volume.restrict (Ioi 0)) := by
    have hG : StronglyMeasurable (Function.uncurry fun (r τ : ℝ) =>
        (g τ : ℂ) * (1 + ((r : ℂ) * exp (θ * I)) * τ)⁻¹) := by
      refine Measurable.stronglyMeasurable ?_
      fun_prop
    exact (hG.integral_prod_right (ν := volume.restrict (Ioo 0 1))).aestronglyMeasurable
  have hJi : IntegrableOn (fun r => (ρ r : ℂ) * q r) (Ioi 0) := by
    refine Integrable.mono' (hρi.mul_const C)
        ((hρi.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul hqm) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    have hr : (0 : ℝ) < r := hr
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hqn r hr.le) (by positivity)
  set J : ℂ := ∫ r in Ioi (0 : ℝ), (ρ r : ℂ) * q r with hJ
  have hJre : J.re = ∫ r in Ioi (0 : ℝ), ρ r * (q r).re := by
    rw [hJ, ← RCLike.re_to_complex, ← integral_re hJi]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [RCLike.re_to_complex]; rw [re_ofReal_mul]
  have hρq : IntegrableOn (fun r => ρ r * (q r).re) (Ioi 0) := by
    refine (hJi.re).congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [RCLike.re_to_complex]; rw [re_ofReal_mul]
  have hρ0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ ρ r := fun r hr => by
    have hr : (0 : ℝ) < r := hr
    simp only [hρ]; positivity
  have hJ0 : 0 ≤ J.re := by
    rw [hJre]; exact setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (hρ0 r hr) (hqre r (le_of_lt hr)).1
  have hJ1 : J.re ≤ C * K := by
    rw [hJre]
    calc ∫ r in Ioi (0 : ℝ), ρ r * (q r).re ≤ ∫ r in Ioi (0 : ℝ), ρ r * C :=
          setIntegral_mono_on hρq (hρi.mul_const C) measurableSet_Ioi fun r hr =>
            mul_le_mul_of_nonneg_left (hqre r (le_of_lt hr)).2 (hρ0 r hr)
      _ = C * K := by
          rw [integral_mul_const, hρ, StieltjesBounds.gamma_integral hbN hW, hK]; ring
  rcases eq_or_lt_of_le hC0 with hC0' | hCpos
  · -- degenerate weight
    have hJz : J = 0 := by
      have : ‖J‖ ≤ 0 := by
        rw [hJ]
        refine norm_integral_le_of_norm_le (g := fun _ => (0 : ℝ)) (integrable_zero _ _ _) ?_
          |>.trans (by simp)
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
        have hr : (0 : ℝ) < r := hr
        rw [norm_mul]
        have := hqn r hr.le
        rw [← hC0'] at this
        nlinarith [norm_nonneg (q r), norm_nonneg ((ρ r : ℂ))]
      exact norm_le_zero_iff.mp this
    refine ⟨0, 0, le_rfl, zero_le_one, ?_⟩
    rw [hJz, ← hC0']; simp
  · refine ⟨J.re / (C * K), J.im / (C * K), div_nonneg hJ0 (by positivity),
      (div_le_one (by positivity)).mpr hJ1, ?_⟩
    have hCK : ((C * K : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hAB : (((J.re / (C * K) : ℝ) : ℂ) + ((J.im / (C * K) : ℝ) : ℂ) * I) =
        J / ((C * K : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, div_ofReal_re]; ring
      · rw [add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, div_ofReal_im]; ring
    rw [hAB, div_mul_eq_mul_div, eq_div_iff hCK]
    push_cast; ring

/-- Measurability of `τ ↦ c τ^N w_a(τ)`. -/
theorem DerivativeRemainders.measurable_w (a : ℝ) (N : ℕ) (c : ℝ) :
    Measurable fun τ : ℝ => c * (τ ^ N * StieltjesBounds.w a τ) := by
  unfold StieltjesBounds.w; fun_prop

/-- **The Ai remainder on `|arg z| ≤ π/3`** is `(A + iB)` times the first neglected term,
`0 ≤ A ≤ 1`. -/
theorem DerivativeRemainders.ai_ratio {z : ℂ} (hz : z ≠ 0) (harg : |arg z| ≤ π / 3) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 1 ∧
      airyRemainder .ai N z = (A + B * I) * (airyExpansionCoeff .ai N / airyZetaComplex z ^ N) := by
  have hπ := Real.pi_pos
  have harg' : |arg z| < 2 * π / 3 := by linarith
  obtain ⟨h1, h2⟩ := StieltjesBounds.ai_remainder hz harg' N
  have hθ := StieltjesBounds.theta_lt harg'
  have hcos : 0 ≤ Real.cos (-(3 / 2 * arg z)) := by
    rw [Real.cos_neg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp harg).1],
      by linarith [(abs_le.mp harg).2]⟩
  have hW : 0 < Real.exp (log 2 + airyLogZeta z).re := Real.exp_pos _
  rw [h1, h2, StieltjesBounds.remainder_representation (a := 5 / 6) (b := 1 / 6) (by norm_num)
      (by norm_num) (by norm_num)
    hW hθ N (StieltjesBounds.integrable_kernel hθ hW)]
  set c : ℝ := 1 / (Real.Gamma (5 / 6) * Real.Gamma (1 - 5 / 6)) with hc
  have hQ : ∀ t : ℂ, StieltjesBounds.remainderFactor (5 / 6) N t = ∫ τ in Ioo (0 : ℝ) 1,
      ((c * (τ ^ N * StieltjesBounds.w (5 / 6) τ) : ℝ) : ℂ) * (1 + t * τ)⁻¹ := by
    intro t; unfold StieltjesBounds.remainderFactor; rw [← hc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    push_cast; ring
  simp_rw [hQ]
  have hc0 : 0 < c := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 - 5 / 6 by norm_num)
    positivity
  obtain ⟨A, B, hA0, hA1, hE⟩ :=
      DerivativeRemainders.ray_ratio (b := 1 / 6) (by norm_num) hW hθ hcos N
    (DerivativeRemainders.measurable_w (5 / 6) N c)
    (fun τ hτ => mul_nonneg hc0.le
        (mul_nonneg (pow_nonneg hτ.1.le _) (StieltjesBounds.w_nonneg _ hτ)))
    ((StieltjesBounds.integrableOn_w (by norm_num) (by norm_num) N).const_mul c)
  refine ⟨A, B, hA0, hA1, ?_⟩
  rw [hE]
  have hcoef : ((-1) ^ N * ∫ τ in Ioo (0 : ℝ) 1, c * (τ ^ N * StieltjesBounds.w (5 / 6) τ) : ℝ) =
      StieltjesBounds.coeff (5 / 6) N := by
    rw [integral_const_mul, StieltjesBounds.moment (by norm_num) (by norm_num) N,
        StieltjesBounds.coeff, hc]
    have h1 : Real.Gamma (1 - 5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h2 : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp
  rw [hcoef]; unfold StieltjesBounds.expansionTerm; ring

/-- `cos (w - π/4)` and `sin (w - π/4)` through `e^{∓iw}`. -/
theorem DerivativeRemainders.cos_sin (w : ℂ) :
    cos (w - π / 4) = exp (π * I / 4) / 2 * exp (-(w * I)) + exp (-(π * I / 4)) / 2 * exp (w * I) ∧
    sin (w - π / 4) =
      I * (exp (π * I / 4) / 2 * exp (-(w * I)) - exp (-(π * I / 4)) / 2 * exp (w * I)) := by
  have e1 : exp ((w - π / 4) * I) = exp (-(π * I / 4)) * exp (w * I) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(w - π / 4) * I) = exp (π * I / 4) * exp (-(w * I)) := by
    rw [← exp_add]; congr 1; ring
  constructor
  · rw [Complex.cos, e1, e2]; ring
  · rw [Complex.sin, e1, e2]
    field_simp

/-- `Ai(-z)` through the even and odd parts of the normalized `Ai`, exactly (DLMF 9.7.9). -/
theorem DerivativeRemainders.airyAi_neg {z : ℂ} (hz0 : z ≠ 0) (hz3 : |arg z| < 2 * π / 3) :
    airyAi (-z) = airyOscillatoryPrefactor .ai z *
      (cos (airyZetaComplex z - π / 4) *
          RotatedExpansions.even (fun w => airyAi w / airyPrefactor .ai w) z +
        sin (airyZetaComplex z - π / 4) *
          RotatedExpansions.odd (fun w => airyAi w / airyPrefactor .ai w) z) := by
  obtain ⟨u4, um4, u3, um3, u2, um2, u12⟩ := RotatedExpansions.u_powers
  set u := exp (π * I / 12) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  obtain ⟨d1, d2, d3, d4⟩ := RotatedExpansions.third_data hz0 hz3
  have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
  have hp1 := RotatedExpansions.prefactor_ne_zero .ai
      (mul_ne_zero hz0 (exp_ne_zero ((π / 3 : ℝ) * I)))
  have hp2 := RotatedExpansions.prefactor_ne_zero .ai
    (mul_ne_zero hz0 (exp_ne_zero ((-(π / 3) : ℝ) * I)))
  obtain ⟨hc, hs⟩ := DerivativeRemainders.cos_sin (airyZetaComplex z)
  rw [hc, hs]
  rw [RotatedExpansions.airyAi_neg z]
  rw [show airyAi (z * exp ((π / 3 : ℝ) * I)) = airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) *
      (airyAi (z * exp ((π / 3 : ℝ) * I)) / airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I))) by
      field_simp,
    show airyAi (z * exp ((-(π / 3) : ℝ) * I)) =
      airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) *
      (airyAi (z * exp ((-(π / 3) : ℝ) * I)) /
        airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I))) by field_simp]
  rw [← mul_assoc, ← mul_assoc]
  rw [RotatedExpansions.decomposition (fun w => airyAi w / airyPrefactor .ai w)]
  have ep : exp (π * I / 3) * airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) =
      airyOscillatoryPrefactor .ai z * (exp (π * I / 4) / 2 * exp (-(airyZetaComplex z * I))) := by
    simp only [airyPrefactor, airyOscillatoryPrefactor]
    rw [d1, d3, u4, u3]
    field_simp
    rw [hu]; ring_nf
  have em : exp (-π * I / 3) * airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) =
      airyOscillatoryPrefactor .ai z * (exp (-(π * I / 4)) / 2 * exp (airyZetaComplex z * I)) := by
    simp only [airyPrefactor, airyOscillatoryPrefactor]
    rw [d2, d4, um4, um3, neg_neg]
    field_simp
    rw [hu]; ring_nf
  rw [ep, em]
  ring

/-- `Bi(-z)` through the even and odd parts of the normalized `Ai`, exactly (DLMF 9.7.11). -/
theorem DerivativeRemainders.airyBi_neg {z : ℂ} (hz0 : z ≠ 0) (hz3 : |arg z| < 2 * π / 3) :
    airyBi (-z) = airyOscillatoryPrefactor .ai z *
      (-sin (airyZetaComplex z - π / 4) *
          RotatedExpansions.even (fun w => airyAi w / airyPrefactor .ai w) z +
        cos (airyZetaComplex z - π / 4) *
          RotatedExpansions.odd (fun w => airyAi w / airyPrefactor .ai w) z) := by
  obtain ⟨u4, um4, u3, um3, u2, um2, u12⟩ := RotatedExpansions.u_powers
  set u := exp (π * I / 12) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  obtain ⟨d1, d2, d3, d4⟩ := RotatedExpansions.third_data hz0 hz3
  have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
  have hp1 := RotatedExpansions.prefactor_ne_zero .ai
    (mul_ne_zero hz0 (exp_ne_zero ((π / 3 : ℝ) * I)))
  have hp2 := RotatedExpansions.prefactor_ne_zero .ai
    (mul_ne_zero hz0 (exp_ne_zero ((-(π / 3) : ℝ) * I)))
  have hcs : cos (airyZetaComplex z - π / 4) =
      I * (exp (-(π * I / 4)) / 2 * exp (-(airyZetaComplex z * I)) -
        exp (π * I / 4) / 2 * exp (airyZetaComplex z * I)) ∧
      -sin (airyZetaComplex z - π / 4) = exp (-(π * I / 4)) / 2 * exp (-(airyZetaComplex z * I)) +
        exp (π * I / 4) / 2 * exp (airyZetaComplex z * I) := by
    rw [show cos (airyZetaComplex z - π / 4) = sin (airyZetaComplex z - π / 4 + π / 2) from
        (Complex.sin_add_pi_div_two _).symm,
      show sin (airyZetaComplex z - π / 4) = -cos (airyZetaComplex z - π / 4 + π / 2) by
        rw [Complex.cos_add_pi_div_two]; ring]
    simp only [Complex.cos, Complex.sin]
    have e1 : exp ((airyZetaComplex z - π / 4 + π / 2) * I) =
        exp (π * I / 4) * exp (airyZetaComplex z * I) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(airyZetaComplex z - π / 4 + π / 2) * I) =
        exp (-(π * I / 4)) * exp (-(airyZetaComplex z * I)) := by
      rw [← exp_add]; congr 1; ring
    rw [e1, e2]
    constructor
    · field_simp
    · ring
  rw [hcs.1, hcs.2]
  rw [RotatedExpansions.airyBi_neg z]
  rw [show airyAi (z * exp ((π / 3 : ℝ) * I)) =
      airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) *
      (airyAi (z * exp ((π / 3 : ℝ) * I)) /
        airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I))) by field_simp,
    show airyAi (z * exp ((-(π / 3) : ℝ) * I)) =
      airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) *
      (airyAi (z * exp ((-(π / 3) : ℝ) * I)) /
        airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I))) by field_simp]
  rw [← mul_assoc, ← mul_assoc]
  rw [RotatedExpansions.decomposition (fun w => airyAi w / airyPrefactor .ai w)]
  have ep : exp (-π * I / 6) * airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) =
      airyOscillatoryPrefactor .ai z *
        (exp (-(π * I / 4)) / 2 * exp (-(airyZetaComplex z * I))) := by
    simp only [airyPrefactor, airyOscillatoryPrefactor]
    rw [d1, d3, ← hu, um2, um3]
    field_simp
  have em : exp (π * I / 6) * airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) =
      airyOscillatoryPrefactor .ai z * (exp (π * I / 4) / 2 * exp (airyZetaComplex z * I)) := by
    simp only [airyPrefactor, airyOscillatoryPrefactor]
    rw [d2, d4, ← hu, u2, u3, neg_neg]
    field_simp
  rw [ep, em]
  ring

/-- The even part of `(Σ_{k<2N} c_k (iZ)^{-k} + Σ_{k<2N} c_k (-iZ)^{-k})/2`. -/
theorem DerivativeRemainders.sum_even (c : ℕ → ℂ) {Z : ℂ} (hZ : Z ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range (2 * N), c k / (Z * I) ^ k +
        ∑ k ∈ Finset.range (2 * N), c k / (-(Z * I)) ^ k) / 2 =
      ∑ j ∈ Finset.range N, (-1 : ℂ) ^ j * c (2 * j) / Z ^ (2 * j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hm : ((-1 : ℂ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
    have hm0 : ((-1 : ℂ) ^ N) ≠ 0 := pow_ne_zero _ (by norm_num)
    have p1 : (Z * I) ^ (2 * N) = (-1) ^ N * Z ^ (2 * N) := by
      rw [mul_pow, pow_mul I, I_sq]; ring
    have p2 : (-(Z * I)) ^ (2 * N) = (-1) ^ N * Z ^ (2 * N) := by
      rw [pow_mul, neg_sq, ← pow_mul, p1]
    have p3 : (Z * I) ^ (2 * N + 1) = (-1) ^ N * Z ^ (2 * N) * (Z * I) := by
      rw [pow_succ, p1]
    have p4 : (-(Z * I)) ^ (2 * N + 1) = -((-1) ^ N * Z ^ (2 * N) * (Z * I)) := by
      rw [pow_succ, p2]; ring
    have hZ2 : Z ^ (2 * N) ≠ 0 := pow_ne_zero _ hZ
    have hs : ∀ f : ℕ → ℂ, ∑ k ∈ Finset.range (2 * (N + 1)), f k =
        ∑ k ∈ Finset.range (2 * N), f k + f (2 * N) + f (2 * N + 1) := fun f => by
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have key : (c (2 * N) / (Z * I) ^ (2 * N) + c (2 * N + 1) / (Z * I) ^ (2 * N + 1) +
        (c (2 * N) / (-(Z * I)) ^ (2 * N) + c (2 * N + 1) / (-(Z * I)) ^ (2 * N + 1))) / 2 =
        (-1) ^ N * c (2 * N) / Z ^ (2 * N) := by
      rw [p1, p2, p3, p4]
      have hI : I ≠ 0 := I_ne_zero
      field_simp
      linear_combination (-(2 * c (2 * N) * Z * I)) * hm
    rw [hs, hs, Finset.sum_range_succ]
    linear_combination ih + key

/-- The odd part of `(Σ_{k≤2N} c_k (iZ)^{-k} - Σ_{k≤2N} c_k (-iZ)^{-k})/(2i)`. -/
theorem DerivativeRemainders.sum_odd (c : ℕ → ℂ) {Z : ℂ} (hZ : Z ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range (2 * N + 1), c k / (Z * I) ^ k -
        ∑ k ∈ Finset.range (2 * N + 1), c k / (-(Z * I)) ^ k) / (2 * I) =
      ∑ j ∈ Finset.range N, -((-1 : ℂ) ^ j * c (2 * j + 1)) / Z ^ (2 * j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hm : ((-1 : ℂ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
    have hm0 : ((-1 : ℂ) ^ N) ≠ 0 := pow_ne_zero _ (by norm_num)
    have p1 : (Z * I) ^ (2 * N) = (-1) ^ N * Z ^ (2 * N) := by
      rw [mul_pow, pow_mul I, I_sq]; ring
    have p3 : (Z * I) ^ (2 * N + 1) = (-1) ^ N * Z ^ (2 * N) * (Z * I) := by
      rw [pow_succ, p1]
    have p4 : (-(Z * I)) ^ (2 * N + 1) = -((-1) ^ N * Z ^ (2 * N) * (Z * I)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul, p1]; ring
    have p5 : (Z * I) ^ (2 * N + 2) = -((-1) ^ N * Z ^ (2 * N) * Z ^ 2) := by
      rw [pow_succ, pow_succ, p1]; ring_nf; rw [I_sq]; ring
    have p6 : (-(Z * I)) ^ (2 * N + 2) = -((-1) ^ N * Z ^ (2 * N) * Z ^ 2) := by
      rw [pow_succ, pow_succ, pow_mul, neg_sq, ← pow_mul, p1]; ring_nf; rw [I_sq]; ring
    have hZ2 : Z ^ (2 * N) ≠ 0 := pow_ne_zero _ hZ
    have hs : ∀ f : ℕ → ℂ, ∑ k ∈ Finset.range (2 * (N + 1) + 1), f k =
        ∑ k ∈ Finset.range (2 * N + 1), f k + f (2 * N + 1) + f (2 * N + 2) := fun f => by
      rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
    have key : (c (2 * N + 1) / (Z * I) ^ (2 * N + 1) + c (2 * N + 2) / (Z * I) ^ (2 * N + 2) -
        (c (2 * N + 1) / (-(Z * I)) ^ (2 * N + 1) + c (2 * N + 2) / (-(Z * I)) ^ (2 * N + 2))) /
          (2 * I) = -((-1) ^ N * c (2 * N + 1)) / Z ^ (2 * N + 1) := by
      rw [p3, p4, p5, p6]
      have hI : I ≠ 0 := I_ne_zero
      field_simp
      linear_combination (-(2 * c (2 * N + 1) * Z ^ 2 * Z ^ (2 * N))) * hm +
        (2 * c (2 * N + 1) * Z ^ 2 * Z ^ (2 * N) * (-1) ^ N * (-1) ^ N) * I_sq
    rw [hs, hs, Finset.sum_range_succ
        (fun j => -((-1 : ℂ) ^ j * c (2 * j + 1)) / Z ^ (2 * j + 1)) N]
    linear_combination ih + key

/-- The normalized `Ai`. -/
theorem DerivativeRemainders.comp_false {x : ℝ} (hx : 0 < x) :
    airyOscillatoryComponent false 0 x =
        RotatedExpansions.even (fun w => airyAi w / airyPrefactor .ai w) x ∧
    airyOscillatoryComponent false 1 x =
        RotatedExpansions.odd (fun w => airyAi w / airyPrefactor .ai w) x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have harg : |arg (x : ℂ)| < 2 * π / 3 := by
    rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  have hA := DerivativeRemainders.airyAi_neg hx0 harg
  have hB := DerivativeRemainders.airyBi_neg hx0 harg
  rw [RealRemainders.zeta_ofReal hx] at hA hB
  have hP : airyOscillatoryPrefactor .ai (x : ℂ) ≠ 0 := by
    simp only [airyOscillatoryPrefactor]
    have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq : (x : ℂ) ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
    exact one_div_ne_zero (mul_ne_zero hπs hq)
  have hcs := Complex.cos_sq_add_sin_sq (((airyZeta x : ℝ) : ℂ) - π / 4)
  simp only [airyOscillatoryComponent, Bool.false_eq_true, ite_false, Fin.val_zero, Fin.val_one,
    ite_true, one_ne_zero]
  rw [hA, hB]
  constructor
  · rw [div_eq_iff hP]
    linear_combination (airyOscillatoryPrefactor .ai (x : ℂ) *
      RotatedExpansions.even (fun w => airyAi w / airyPrefactor .ai w) x) * hcs
  · rw [div_eq_iff hP]
    linear_combination (airyOscillatoryPrefactor .ai (x : ℂ) *
      RotatedExpansions.odd (fun w => airyAi w / airyPrefactor .ai w) x) * hcs

/-- A complex number with zero imaginary part is the cast of its real part. -/
theorem DerivativeRemainders.eq_ofReal {w : ℂ} (h : w.im = 0) : w = (w.re : ℂ) :=
  Complex.ext (by simp) (by simp [h])

/-- The oscillatory components are real on the positive axis. -/
theorem DerivativeRemainders.comp_im (derivative : Bool) (parity : Fin 2) {x : ℝ} (hx : 0 < x) :
    (airyOscillatoryComponent derivative parity x).im = 0 := by
  have hneg : (-(x : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; ring
  have hA := DerivativeRemainders.eq_ofReal (w := airyAi (-(x : ℂ)))
      (by rw [hneg]; exact airyAi_ofReal_im _)
  have hB := DerivativeRemainders.eq_ofReal (w := airyBi (-(x : ℂ)))
      (by rw [hneg]; exact airyBi_ofReal_im _)
  have hA' := DerivativeRemainders.eq_ofReal (w := airyAiDeriv (-(x : ℂ)))
    (by rw [hneg]; exact airyAiDeriv_ofReal_im _)
  have hB' := DerivativeRemainders.eq_ofReal (w := airyBiDeriv (-(x : ℂ)))
    (by rw [hneg]; exact airyBiDeriv_ofReal_im _)
  have hq : (x : ℂ) ^ (1 / 4 : ℂ) = ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow hx.le]; push_cast; rfl
  have hc : cos (((airyZeta x : ℝ) : ℂ) - π / 4) = ((Real.cos (airyZeta x - π / 4) : ℝ) : ℂ) := by
    push_cast; rfl
  have hs : sin (((airyZeta x : ℝ) : ℂ) - π / 4) = ((Real.sin (airyZeta x - π / 4) : ℝ) : ℂ) := by
    push_cast; rfl
  cases derivative <;> simp only [airyOscillatoryComponent, Bool.false_eq_true, ite_false, ite_true,
    airyOscillatoryPrefactor, hq, hc, hs] <;> split_ifs <;>
    first
    | rw [hA, hB]; norm_cast
    | rw [hA', hB']; norm_cast

/-- The truncated oscillatory sums are real on the positive axis. -/
theorem DerivativeRemainders.oscSum_im (derivative : Bool) (parity N : ℕ) {x : ℝ} (hx : 0 < x) :
    (airyOscillatorySum derivative parity N x).im = 0 := by
  unfold airyOscillatorySum
  rw [RealRemainders.zeta_ofReal hx, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [show (-1 : ℂ) ^ k *
      ((if derivative then airyV (2 * k + parity) else airyU (2 * k + parity) : ℝ) : ℂ)
      / ((airyZeta x : ℝ) : ℂ) ^ (2 * k + parity) = (((-1) ^ k *
        (if derivative then airyV (2 * k + parity) else airyU (2 * k + parity)) /
          airyZeta x ^ (2 * k + parity) : ℝ) : ℂ) by push_cast; rfl]
  exact ofReal_im _

/-- A real number written as `(A + iB) τ` with `τ` real and `0 ≤ A ≤ 1`. -/
theorem DerivativeRemainders.assemble {D τ : ℂ} {A B τr : ℝ} (hA0 : 0 ≤ A)
    (hA1 : A ≤ 1) (hτ : τ = τr)
    (hD : D = (A + B * I) * τ) (hDim : D.im = 0) : ‖D‖ ≤ ‖τ‖ ∧ D.re = A * τr := by
  have hre : D.re = A * τr := by rw [hD, hτ]; simp
  refine ⟨?_, hre⟩
  rw [DerivativeRemainders.eq_ofReal hDim, hre, hτ, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hA0]
  exact mul_le_of_le_one_left (abs_nonneg _) hA1

/-- The `Ai` coefficients: even ones are `u_{2j}`, odd ones `-u_{2j+1}`. -/
theorem DerivativeRemainders.coeff_ai (j : ℕ) :
    airyExpansionCoeff .ai (2 * j) = airyU (2 * j) ∧
      airyExpansionCoeff .ai (2 * j + 1) = -(airyU (2 * j + 1) : ℂ) := by
  have h := RotatedExpansions.coeff_parity .ai (Or.inl rfl) j
  simpa using h

/-- Rotating `x > 0` by `±π/3`. -/
theorem DerivativeRemainders.rotation_data {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * exp ((π / 3 : ℝ) * I) ≠ 0 ∧ |arg ((x : ℂ) * exp ((π / 3 : ℝ) * I))| ≤ π / 3 ∧
    (x : ℂ) * exp ((-(π / 3) : ℝ) * I) ≠
        0 ∧ |arg ((x : ℂ) * exp ((-(π / 3) : ℝ) * I))| ≤ π / 3 := by
  have hπ := Real.pi_pos
  refine ⟨RotatedExpansions.ofReal_mul_exp_ne_zero hx _, ?_,
      RotatedExpansions.ofReal_mul_exp_ne_zero hx _, ?_⟩
  · rw [RotatedExpansions.arg_ofReal_mul_exp hx (by linarith) (by linarith),
        abs_of_pos (by positivity)]
  · rw [RotatedExpansions.arg_ofReal_mul_exp hx (by linarith) (by linarith), abs_neg,
        abs_of_pos (by positivity)]

/-- **Signed even bound, abstract form.** If the remainders of `Φ` after `2N` terms at
`x e^{±iπ/3}` are `(A + iB)` times the first neglected term with `0 ≤ A ≤ 1`, and the even part
minus its truncated series is real, then that difference is enclosed by its first neglected term,
with the same sign. -/
theorem DerivativeRemainders.even_bound (Φ : ℂ → ℂ) (c : ℕ → ℂ) (u : ℕ → ℝ)
    (hc : ∀ j, c (2 * j) = u (2 * j))
    {x : ℝ} (hx : 0 < x) (N : ℕ)
    (hp : ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 1 ∧ Φ ((x : ℂ) * exp ((π / 3 : ℝ) * I)) -
      ∑ k ∈ Finset.range (2 * N), c k / airyZetaComplex ((x : ℂ) * exp ((π / 3 : ℝ) * I)) ^ k =
        (A + B * I) * (c (2 * N) / airyZetaComplex ((x : ℂ) * exp ((π / 3 : ℝ) * I)) ^ (2 * N)))
    (hm : ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 1 ∧ Φ ((x : ℂ) * exp ((-(π / 3) : ℝ) * I)) -
      ∑ k ∈ Finset.range (2 * N), c k / airyZetaComplex ((x : ℂ) * exp ((-(π / 3) : ℝ) * I)) ^ k =
        (A + B * I) * (c (2 * N) / airyZetaComplex ((x : ℂ) * exp ((-(π / 3) : ℝ) * I)) ^ (2 * N)))
    (hre : (RotatedExpansions.even Φ x - ∑ j ∈ Finset.range N,
      (-1 : ℂ) ^ j * (u (2 * j) : ℂ) / airyZetaComplex x ^ (2 * j)).im = 0) :
    ‖RotatedExpansions.even Φ x - ∑ j ∈ Finset.range N,
        (-1 : ℂ) ^ j * (u (2 * j) : ℂ) / airyZetaComplex x ^ (2 * j)‖ ≤
        ‖(-1 : ℂ) ^ N * (u (2 * N) : ℂ) / airyZetaComplex x ^ (2 * N)‖ ∧
      0 ≤ (RotatedExpansions.even Φ x - ∑ j ∈ Finset.range N,
        (-1 : ℂ) ^ j * (u (2 * j) : ℂ) / airyZetaComplex x ^ (2 * j)).re *
        ((-1 : ℝ) ^ N * u (2 * N)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have harg : |arg (x : ℂ)| < 2 * π / 3 := by
    rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  obtain ⟨d1, d2, -, -⟩ := RotatedExpansions.third_data hx0 harg
  obtain ⟨Ap, Bp, hAp0, hAp1, hp⟩ := hp
  obtain ⟨Am, Bm, hAm0, hAm1, hm⟩ := hm
  set Z := airyZetaComplex (x : ℂ) with hZ
  have hZ0 : Z ≠ 0 := StieltjesBounds.zeta_ne_zero hx0
  set τr : ℝ := (-1) ^ N * u (2 * N) / airyZeta x ^ (2 * N) with hτr
  have hτ : (-1 : ℂ) ^ N * (u (2 * N) : ℂ) / Z ^ (2 * N) = (τr : ℂ) := by
    rw [hZ, RealRemainders.zeta_ofReal hx, hτr]; push_cast; ring
  have p1 : (Z * I) ^ (2 * N) = (-1) ^ N * Z ^ (2 * N) := by
    rw [mul_pow, pow_mul I, I_sq]; ring
  have p2 : (-(Z * I)) ^ (2 * N) = (-1) ^ N * Z ^ (2 * N) := by
    rw [pow_mul, neg_sq, ← pow_mul, p1]
  have hm2 : ((-1 : ℂ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
  have hZN : Z ^ (2 * N) ≠ 0 := pow_ne_zero _ hZ0
  have ht : ∀ W : ℂ, W ^ (2 * N) = (-1) ^ N * Z ^ (2 * N) →
      c (2 * N) / W ^ (2 * N) = (τr : ℂ) := by
    intro W hW
    rw [hW, hc N, ← hτ]
    field_simp
    linear_combination (-(u (2 * N) : ℂ)) * hm2
  rw [d1, ht _ p1] at hp
  rw [d2, ht _ p2] at hm
  have hE : RotatedExpansions.even Φ x - ∑ j ∈ Finset.range N,
      (-1 : ℂ) ^ j * (u (2 * j) : ℂ) / Z ^ (2 * j) =
      (((Ap + Am) / 2 : ℝ) + ((Bp + Bm) / 2 : ℝ) * I) * (τr : ℂ) := by
    have hS := DerivativeRemainders.sum_even c hZ0 N
    simp only [hc] at hS
    rw [← hS, RotatedExpansions.even]
    push_cast at hp hm ⊢
    linear_combination (1 / 2 : ℂ) * hp + (1 / 2 : ℂ) * hm
  obtain ⟨h1, h2⟩ := DerivativeRemainders.assemble (by linarith) (by linarith) rfl hE hre
  refine ⟨by rwa [hτ], ?_⟩
  rw [h2, hτr]
  have hz : 0 < airyZeta x := airyZeta_pos hx
  have : 0 ≤ ((-1 : ℝ) ^ N * u (2 * N)) ^ 2 / airyZeta x ^ (2 * N) := by positivity
  calc (0 : ℝ) ≤ (Ap + Am) / 2 * (((-1 : ℝ) ^ N * u (2 * N)) ^ 2 / airyZeta x ^ (2 * N)) :=
        mul_nonneg (by linarith) this
    _ = _ := by ring

/-- **Signed odd bound, abstract form.** -/
theorem DerivativeRemainders.odd_bound (Φ : ℂ → ℂ) (c : ℕ → ℂ) (u : ℕ → ℝ)
    (hc : ∀ j, c (2 * j + 1) = -(u (2 * j + 1) : ℂ)) {x : ℝ} (hx : 0 < x) (N : ℕ)
    (hp : ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 1 ∧ Φ ((x : ℂ) * exp ((π / 3 : ℝ) * I)) -
      ∑ k ∈ Finset.range (2 * N + 1), c k / airyZetaComplex ((x : ℂ) * exp ((π / 3 : ℝ) * I)) ^ k =
        (A + B * I) * (c (2 * N + 1) /
          airyZetaComplex ((x : ℂ) * exp ((π / 3 : ℝ) * I)) ^ (2 * N + 1)))
    (hm : ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 1 ∧ Φ ((x : ℂ) * exp ((-(π / 3) : ℝ) * I)) -
      ∑ k ∈ Finset.range (2 * N + 1), c k /
        airyZetaComplex ((x : ℂ) * exp ((-(π / 3) : ℝ) * I)) ^ k =
        (A + B * I) * (c (2 * N + 1) /
          airyZetaComplex ((x : ℂ) * exp ((-(π / 3) : ℝ) * I)) ^ (2 * N + 1)))
    (hre : (RotatedExpansions.odd Φ x - ∑ j ∈ Finset.range N,
      (-1 : ℂ) ^ j * (u (2 * j + 1) : ℂ) / airyZetaComplex x ^ (2 * j + 1)).im = 0) :
    ‖RotatedExpansions.odd Φ x - ∑ j ∈ Finset.range N,
        (-1 : ℂ) ^ j * (u (2 * j + 1) : ℂ) / airyZetaComplex x ^ (2 * j + 1)‖ ≤
        ‖(-1 : ℂ) ^ N * (u (2 * N + 1) : ℂ) / airyZetaComplex x ^ (2 * N + 1)‖ ∧
      0 ≤ (RotatedExpansions.odd Φ x - ∑ j ∈ Finset.range N,
        (-1 : ℂ) ^ j * (u (2 * j + 1) : ℂ) / airyZetaComplex x ^ (2 * j + 1)).re *
        ((-1 : ℝ) ^ N * u (2 * N + 1)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have harg : |arg (x : ℂ)| < 2 * π / 3 := by
    rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  obtain ⟨d1, d2, -, -⟩ := RotatedExpansions.third_data hx0 harg
  obtain ⟨Ap, Bp, hAp0, hAp1, hp⟩ := hp
  obtain ⟨Am, Bm, hAm0, hAm1, hm⟩ := hm
  set Z := airyZetaComplex (x : ℂ) with hZ
  have hZ0 : Z ≠ 0 := StieltjesBounds.zeta_ne_zero hx0
  set τr : ℝ := (-1) ^ N * u (2 * N + 1) / airyZeta x ^ (2 * N + 1) with hτr
  have hτ : (-1 : ℂ) ^ N * (u (2 * N + 1) : ℂ) / Z ^ (2 * N + 1) = (τr : ℂ) := by
    rw [hZ, RealRemainders.zeta_ofReal hx, hτr]; push_cast; ring
  have p1 : (Z * I) ^ (2 * N) = (-1) ^ N * Z ^ (2 * N) := by
    rw [mul_pow, pow_mul I, I_sq]; ring
  have p3 : (Z * I) ^ (2 * N + 1) = (-1) ^ N * Z ^ (2 * N) * (Z * I) := by
    rw [pow_succ, p1]
  have p4 : (-(Z * I)) ^ (2 * N + 1) = -((-1) ^ N * Z ^ (2 * N) * (Z * I)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, p1]; ring
  have hm2 : ((-1 : ℂ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
  have hZN : Z ^ (2 * N) ≠ 0 := pow_ne_zero _ hZ0
  have hI : I ≠ 0 := I_ne_zero
  have htp : c (2 * N + 1) / (Z * I) ^ (2 * N + 1) = I * (τr : ℂ) := by
    rw [p3, hc N, ← hτ, pow_succ]
    field_simp
    linear_combination (u (2 * N + 1) : ℂ) * hm2 +
      (-((u (2 * N + 1) : ℂ) * (-1) ^ N * (-1) ^ N)) * I_sq
  have htm : c (2 * N + 1) / (-(Z * I)) ^ (2 * N + 1) = -(I * (τr : ℂ)) := by
    rw [p4, div_neg, ← p3, htp]
  rw [d1, htp] at hp
  rw [d2, htm] at hm
  have hE : RotatedExpansions.odd Φ x - ∑ j ∈ Finset.range N,
      (-1 : ℂ) ^ j * (u (2 * j + 1) : ℂ) / Z ^ (2 * j + 1) =
      (((Ap + Am) / 2 : ℝ) + ((Bp + Bm) / 2 : ℝ) * I) * (τr : ℂ) := by
    have hS := DerivativeRemainders.sum_odd c hZ0 N
    have hS' : ∑ j ∈ Finset.range N, (-1 : ℂ) ^ j * (u (2 * j + 1) : ℂ) / Z ^ (2 * j + 1) =
        ∑ j ∈ Finset.range N, -((-1 : ℂ) ^ j * c (2 * j + 1)) / Z ^ (2 * j + 1) :=
      Finset.sum_congr rfl fun j _ => by rw [hc j]; ring
    rw [hS', ← hS, RotatedExpansions.odd]
    rw [div_sub_div_same, div_eq_iff (mul_ne_zero two_ne_zero hI)]
    push_cast at hp hm ⊢
    linear_combination hp - hm
  obtain ⟨h1, h2⟩ := DerivativeRemainders.assemble (by linarith) (by linarith) rfl hE hre
  refine ⟨by rwa [hτ], ?_⟩
  rw [h2, hτr]
  have hz : 0 < airyZeta x := airyZeta_pos hx
  have : 0 ≤ ((-1 : ℝ) ^ N * u (2 * N + 1)) ^ 2 / airyZeta x ^ (2 * N + 1) := by positivity
  calc (0 : ℝ) ≤ (Ap + Am) / 2 *
        (((-1 : ℝ) ^ N * u (2 * N + 1)) ^ 2 / airyZeta x ^ (2 * N + 1)) :=
        mul_nonneg (by linarith) this
    _ = _ := by ring

/-- The remainder of the normalized `Ai` in the form used by the abstract bounds. -/
theorem DerivativeRemainders.ai_ratio' {w : ℂ} (hw : w ≠ 0) (harg : |arg w| ≤ π / 3) (M : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 1 ∧ airyAi w / airyPrefactor .ai w -
      ∑ k ∈ Finset.range M, airyExpansionCoeff .ai k / airyZetaComplex w ^ k =
        (A + B * I) * (airyExpansionCoeff .ai M / airyZetaComplex w ^ M) := by
  obtain ⟨A, B, h0, h1, h⟩ := DerivativeRemainders.ai_ratio hw harg M
  exact ⟨A, B, h0, h1, by rw [← h]; rfl⟩

/-- DLMF §9.7(iii) for the even subseries of the `Ai`, `Bi` oscillatory expansions. -/
theorem DerivativeRemainders.oscillatory_even {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ‖airyOscillatoryComponent false 0 x - airyOscillatorySum false 0 N x‖ ≤
        ‖(-1 : ℂ) ^ N * (airyU (2 * N) : ℂ) / airyZetaComplex x ^ (2 * N)‖ ∧
      0 ≤ (airyOscillatoryComponent false 0 x - airyOscillatorySum false 0 N x).re *
        ((-1 : ℝ) ^ N * airyU (2 * N)) := by
  obtain ⟨hp0, hpa, hm0, hma⟩ := DerivativeRemainders.rotation_data hx
  have hS : airyOscillatorySum false 0 N x = ∑ j ∈ Finset.range N,
      (-1 : ℂ) ^ j * (airyU (2 * j) : ℂ) / airyZetaComplex x ^ (2 * j) := by
    simp [airyOscillatorySum]
  have hre := (DerivativeRemainders.comp_im false 0 hx)
  have hre' := DerivativeRemainders.oscSum_im false 0 N hx
  rw [hS] at hre'
  rw [(DerivativeRemainders.comp_false hx).1] at hre ⊢
  rw [hS]
  exact DerivativeRemainders.even_bound _ (airyExpansionCoeff .ai) airyU
      (fun j => (DerivativeRemainders.coeff_ai j).1) hx N
    (DerivativeRemainders.ai_ratio' hp0 hpa _) (DerivativeRemainders.ai_ratio' hm0 hma _)
    (by rw [sub_im, hre, hre', sub_zero])

/-- DLMF §9.7(iii) for the odd subseries of the `Ai`, `Bi` oscillatory expansions. -/
theorem DerivativeRemainders.oscillatory_odd {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ‖airyOscillatoryComponent false 1 x - airyOscillatorySum false 1 N x‖ ≤
        ‖(-1 : ℂ) ^ N * (airyU (2 * N + 1) : ℂ) / airyZetaComplex x ^ (2 * N + 1)‖ ∧
      0 ≤ (airyOscillatoryComponent false 1 x - airyOscillatorySum false 1 N x).re *
        ((-1 : ℝ) ^ N * airyU (2 * N + 1)) := by
  obtain ⟨hp0, hpa, hm0, hma⟩ := DerivativeRemainders.rotation_data hx
  have hS : airyOscillatorySum false 1 N x = ∑ j ∈ Finset.range N,
      (-1 : ℂ) ^ j * (airyU (2 * j + 1) : ℂ) / airyZetaComplex x ^ (2 * j + 1) := by
    simp [airyOscillatorySum]
  have hre := (DerivativeRemainders.comp_im false 1 hx)
  have hre' := DerivativeRemainders.oscSum_im false 1 N hx
  rw [hS] at hre'
  rw [(DerivativeRemainders.comp_false hx).2] at hre ⊢
  rw [hS]
  exact DerivativeRemainders.odd_bound _ (airyExpansionCoeff .ai) airyU
      (fun j => (DerivativeRemainders.coeff_ai j).2) hx N
    (DerivativeRemainders.ai_ratio' hp0 hpa _) (DerivativeRemainders.ai_ratio' hm0 hma _)
    (by rw [sub_im, hre, hre', sub_zero])

end DLMF.Airy
