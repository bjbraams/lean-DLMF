/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Gamma.RecipGammaDeriv
import DLMF.Gamma.VerticalStripAsymptotics
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMFMathlib.Analysis.Complex.BarnesResidue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Estimates for the vertical Barnes representation of the limit function

The exponential Stirling factors of the two Gamma functions cancel on the
positive real argument of the Mellin kernel. Uniform shifted vertical-strip
bounds retain the integrable remaining power of the imaginary coordinate.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Hypergeometric.BarnesLimitFunction

/-- Gamma quotient Γ(−s) divided by Γ(c + s). -/
private def gammaRatio (c s : ℂ) : ℂ := Gamma (-s) / Gamma (c + s)

/-- The Barnes kernel with positive real Mellin argument `x=-z`. -/
@[expose]
def kernel (c : ℂ) (x : ℝ) (s : ℂ) : ℂ := Gamma (-s) * (x : ℂ) ^ s / Gamma (c + s)

/-- Absolute value of the Barnes kernel. -/
private theorem norm_kernel (c : ℂ) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖kernel c x s‖ = x ^ s.re * ‖gammaRatio c s‖ := by
  simp only [kernel, gammaRatio, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  ring

/-- Differentiability of the kernel away from poles. -/
private theorem differentiableAt_kernel {c s : ℂ} {x : ℝ} (hx : 0 < x)
    (hs : ∀ n : ℕ, s ≠ n) : DifferentiableAt ℂ (kernel c x) s := by
  have h₁ : DifferentiableAt ℂ (fun z : ℂ => Gamma (-z)) s :=
    (differentiableAt_Gamma _ (fun n h => hs n (neg_injective h))).comp s
      (differentiableAt_id.neg : DifferentiableAt ℂ (fun z : ℂ => -z) s)
  have h₂ : DifferentiableAt ℂ (fun z : ℂ => (Gamma (c + z))⁻¹) s :=
    (differentiable_one_div_Gamma (c + s)).comp s (differentiableAt_id.const_add _)
  have h₃ : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
    (analyticAt_const.cpow analyticAt_id (ofReal_mem_slitPlane.mpr hx)).differentiableAt
  change DifferentiableAt ℂ (fun z : ℂ => _ / _) s
  simp only [div_eq_mul_inv]
  exact (h₁.mul h₃).mul h₂

/-- Holomorphy of the kernel on a pole free domain. -/
private theorem differentiableOn_kernel {c : ℂ} {x : ℝ} (hx : 0 < x) {u v : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) ∉ Icc u v) :
    DifferentiableOn ℂ (kernel c x) (re ⁻¹' Icc u v) := by
  intro s hs
  refine (differentiableAt_kernel hx (fun n hsn => h n ?_)).differentiableWithinAt
  have hs' : s.re ∈ Icc u v := hs
  simpa only [hsn, natCast_re] using hs'

/-- Continuity of the kernel along the vertical line. -/
private theorem continuous_kernel_line {c : ℂ} {x u : ℝ} (hx : 0 < x)
    (hu : ∀ n : ℕ, u ≠ n) : Continuous (fun t : ℝ => kernel c x ((u : ℂ) + (t : ℂ) * I)) := by
  have hU : Continuous (fun t : ℝ => (u : ℂ) + (t : ℂ) * I) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ContinuousAt.comp'
    (f := fun y : ℝ => (u : ℂ) + (y : ℂ) * I) ?_ hU.continuousAt
  apply (differentiableAt_kernel hx (fun n h => hu n ?_)).continuousAt
  simpa [mul_re] using congrArg Complex.re h

/-- Growth estimate for the gamma quotient. -/
private theorem exists_norm_gammaRatio_le (c : ℂ) (u v : ℝ) :
    ∃ C > 0, ∃ T ≥ (1 : ℝ), ∀ σ ∈ Icc u v, ∀ t : ℝ, T ≤ |t| →
      ‖gammaRatio c ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (-c.re - 2 * u) := by
  obtain ⟨L, _, A, hL, _, hA, hG⟩ :=
    DLMF.Gamma.exists_norm_Gamma_vertical_strip_shift_bounds (c.re + u) (c.re + v) c.im
  obtain ⟨_, U, B, _, hU, _, hN⟩ :=
    DLMF.Gamma.exists_norm_Gamma_vertical_strip_shift_bounds (-v) (-u) 0
  let T := max A B
  refine ⟨U / L, div_pos hU hL, T, hA.trans (le_max_left _ _), fun σ hσ t ht => ?_⟩
  have h₁ : 1 ≤ |t| := hA.trans ((le_max_left _ _).trans ht)
  have ht₀ := zero_lt_one.trans_le h₁
  have hn := (hN (-σ) ⟨neg_le_neg hσ.2, neg_le_neg hσ.1⟩ (-t)
    (by rw [abs_neg]; exact (le_max_right _ _).trans ht)).2
  simp only [zero_add, ofReal_neg, neg_mul, ← neg_add, abs_neg] at hn
  have hd := (hG (c.re + σ) ⟨add_le_add_right hσ.1 _, add_le_add_right hσ.2 _⟩ t
    ((le_max_left _ _).trans ht)).1
  have hd' : ((c.re + σ : ℝ) : ℂ) + (c.im + t : ℝ) * I = c + ((σ : ℂ) + (t : ℂ) * I) := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  rw [hd'] at hd
  simp only [neg_mul] at hd
  let E := Real.exp (-(π * |t|) / 2)
  have hE : 0 < E := Real.exp_pos _
  have hD₀ : 0 < L * (|t| ^ (c.re + σ - 1 / 2) * E) :=
    mul_pos hL (mul_pos (Real.rpow_pos_of_pos ht₀ _) hE)
  rw [gammaRatio, norm_div]
  calc
    _ ≤ (U * (|t| ^ (-σ - 1 / 2) * E)) / (L * (|t| ^ (c.re + σ - 1 / 2) * E)) :=
      div_le_div₀ (by positivity) hn hD₀ hd
    _ = (U / L) * |t| ^ (-c.re - 2 * σ) := by
      rw [← mul_assoc U, ← mul_assoc L, mul_div_mul_right _ _ hE.ne', ← div_mul_div_comm,
        ← Real.rpow_sub ht₀]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith [hσ.1]))
      (div_nonneg hU.le hL.le)

/-- Absolute integrability on a vertical line that lies in the integrable strip and avoids
all nonnegative integer poles. -/
theorem integrable_kernel_line {c : ℂ} {x σ : ℝ} (hx : 0 < x)
    (hσ : (1 - c.re) / 2 < σ) (hreg : ∀ n : ℕ, σ ≠ n) :
    Integrable (fun t : ℝ => kernel c x ((σ : ℂ) + (t : ℂ) * I)) := by
  let f (t : ℝ) := kernel c x ((σ : ℂ) + (t : ℂ) * I)
  let p := -c.re - 2 * σ
  have hp : p < -1 := by dsimp only [p]; linarith
  have hf : Continuous f := continuous_kernel_line hx hreg
  obtain ⟨C, _, T, hT, hbound⟩ := exists_norm_gammaRatio_le c σ σ
  let g (t : ℝ) := (x ^ σ * C) * |t| ^ p
  have hpos : IntegrableOn g (Ici T) := by
    have H : IntegrableOn (fun t : ℝ => (x ^ σ * C) * t ^ p) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt hp zero_lt_one).const_mul (x ^ σ * C)
    have hI : IntegrableOn (fun t : ℝ => (x ^ σ * C) * t ^ p) (Ici T) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (H.mono_set (Ioi_subset_Ioi hT))
    refine hI.congr_fun (fun t ht => ?_) measurableSet_Ici
    simp only [g, abs_of_nonneg (zero_le_one.trans (hT.trans ht))]
  have hneg : IntegrableOn g (Iic (-T)) := by
    have h := (show IntegrableOn g (Ici (-(-T))) by simpa only [neg_neg] using hpos).comp_neg_Iic
    simpa only [g, abs_neg] using h
  have hF (S : Set ℝ) (hS : MeasurableSet S) (hg : IntegrableOn g S)
      (hST : ∀ t ∈ S, T ≤ |t|) : IntegrableOn f S := by
    apply hg.mono' hf.aestronglyMeasurable.restrict
    refine (ae_restrict_iff' hS).mpr (Eventually.of_forall fun t ht => ?_)
    have hr : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp [mul_re]
    dsimp only [f]
    rw [norm_kernel _ hx, hr]
    exact (mul_le_mul_of_nonneg_left (hbound σ ⟨le_rfl, le_rfl⟩ t (hST t ht))
      (Real.rpow_nonneg hx.le _)).trans_eq (by simp only [g, p, mul_assoc])
  refine integrable_iff_integrableAtFilter_atBot_atTop.mpr ⟨⟨?_, ?_⟩, hf.locallyIntegrable⟩
  · exact integrableAtFilter_atBot_iff.mpr ⟨-T, hF (Iic (-T)) measurableSet_Iic hneg fun t ht => by
      have H : t ≤ -T := ht
      linarith [neg_le_abs t]⟩
  · exact integrableAtFilter_atTop_iff.mpr ⟨T, hF (Ici T) measurableSet_Ici hpos
      (fun t ht => ht.trans (le_abs_self t))⟩

/-- Uniform kernel bound on a vertical strip. -/
private theorem exists_norm_kernel_strip_le {c : ℂ} {x u v : ℝ} (hx : 0 < x) (huv : u ≤ v) :
    ∃ C > 0, ∃ T ≥ (1 : ℝ), ∀ σ ∈ Icc u v, ∀ t : ℝ, T ≤ |t| →
      ‖kernel c x ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (-c.re - 2 * u) := by
  obtain ⟨A, hA, T, hT, hΓ⟩ := exists_norm_gammaRatio_le c u v
  have hc : Continuous (fun s : ℝ => x ^ s) := continuous_const.rpow continuous_id
    (fun _ => Or.inl hx.ne')
  obtain ⟨r, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) hc.continuousOn
  refine ⟨x ^ r * A, mul_pos (Real.rpow_pos_of_pos hx _) hA, T, hT, fun σ hσ t ht => ?_⟩
  have hr : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp [mul_re]
  rw [norm_kernel _ hx, hr, mul_assoc]
  exact mul_le_mul (hmax hσ) (hΓ σ hσ t ht) (norm_nonneg _) (Real.rpow_nonneg hx.le _)

/-- Decay of the integrals along horizontal segments. -/
private theorem kernel_horizontal_decay {c : ℂ} {x u v : ℝ} (hx : 0 < x)
    (hu : (1 - c.re) / 2 < u) (huv : u ≤ v) :
    Tendsto (fun T : ℝ => ∫ t in u..v, kernel c x ((t : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ => ∫ t in u..v, kernel c x ((t : ℂ) + (T : ℂ) * I)) atBot (𝓝 0) := by
  obtain ⟨C, _, T₀, _, hΓ⟩ := exists_norm_kernel_strip_le (c := c) hx huv
  let f (T : ℝ) := ∫ t in u..v, kernel c x ((t : ℂ) + (T : ℂ) * I)
  let p := -c.re - 2 * u
  have hp : 0 < -p := by dsimp only [p]; linarith
  have hBound (T : ℝ) (hT : T₀ ≤ |T|) : ‖f T‖ ≤ (C * |v - u|) * |T| ^ p := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := u) (b := v) (f := fun t => kernel c x ((t : ℂ) + (T : ℂ) * I))
      (C := C * |T| ^ p) (fun t ht =>
        hΓ t (by simpa only [uIcc_of_le huv] using uIoc_subset_uIcc ht) T hT)
    exact h.trans_eq (by ring)
  have hLim := (tendsto_rpow_neg_atTop hp).const_mul (C * |v - u|)
  simp only [neg_neg, mul_zero] at hLim
  have H (l : Filter ℝ) (ha : Tendsto (fun t : ℝ => |t|) l atTop) : Tendsto f l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hLim.comp ha))
    filter_upwards [ha.eventually (eventually_ge_atTop T₀)] with T hT
    exact hBound T hT
  refine ⟨H atTop ?_, H atBot ?_⟩
  · exact tendsto_id.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (abs_of_nonneg ht).symm)
  · exact tendsto_neg_atBot_atTop.congr' (by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      exact (abs_of_nonpos ht).symm)

/-- Vertical integral of the limit function kernel. -/
private abbrev lineIntegral (c : ℂ) (x σ : ℝ) : ℂ :=
  ∫ t : ℝ, kernel c x ((σ : ℂ) + (t : ℂ) * I)

/-- The translated vertical line avoids natural numbers. -/
private theorem shifted_line_ne_nat {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 0) (n k : ℕ) :
    ρ + (n : ℝ) ≠ (k : ℝ) := by
  intro h
  have hk : (k : ℝ) < n := by linarith
  have hk' : (k + 1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hk : k < n)
  linarith

/-- Identify the unique natural number in a shifted strip. -/
private theorem only_nat_in_shifted_strip {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 0) (n k : ℕ)
    (hk : (k : ℝ) ∈ Icc (ρ + n) (ρ + ((n + 1 : ℕ) : ℝ))) : k = n := by
  have hk₁ : (n : ℝ) < k + 1 := by linarith [hk.1]
  have hk₂ : (k : ℝ) < n + 1 := by push_cast at hk; linarith [hk.2]
  have h₁ : n < k + 1 := by exact_mod_cast hk₁
  have h₂ : k < n + 1 := by exact_mod_cast hk₂
  omega

/-- Shift the line by one and extract a residue. -/
private theorem lineIntegral_step {c : ℂ} {x ρ : ℝ} (hx : 0 < x)
    (hρ₀ : (1 - c.re) / 2 < ρ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 0) (n : ℕ) :
    lineIntegral c x (ρ + ((n + 1 : ℕ) : ℝ)) - lineIntegral c x (ρ + (n : ℝ)) =
      -(2 * (π : ℂ) * ((-1 : ℂ) ^ n * (x : ℂ) ^ n / (n.factorial * Gamma (c + n)))) := by
  let u := ρ + (n : ℝ)
  let v := ρ + ((n + 1 : ℕ) : ℝ)
  have huv : u < v := by dsimp only [u, v]; push_cast; linarith
  have hu : (1 - c.re) / 2 < u := by dsimp only [u]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ : u < (n : ℂ).re := by simp only [u, natCast_re]; linarith
  have h₂ : (n : ℂ).re < v := by simp only [v, natCast_re, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨G, hG, hGp, hF⟩ := DLMF.Gamma.exists_Gamma_neg_regular_factor_nat n
  let φ (s : ℂ) := G s * (x : ℂ) ^ s / Gamma (c + s)
  have hφdiv {s : ℂ} (hs : s ≠ (n : ℂ)) : φ s / (s - n) = kernel c x s := by
    simp only [φ, kernel, hF s hs, div_eq_mul_inv]
    ring
  have hReg {s : ℂ} (hs : s.re ∈ Icc u v) (hsn : s ≠ (n : ℂ)) (j : ℕ) : s ≠ j := by
    intro H
    have H' := only_nat_in_shifted_strip hρ₁ hρ₂ n j (by simpa only [H, natCast_re] using hs)
    exact hsn (by rw [H, H'])
  have hφ : DifferentiableOn ℂ φ (re ⁻¹' Icc u v) := by
    intro s hs
    by_cases h : s = (n : ℂ)
    · subst s
      have hP : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) (n : ℂ) :=
        (analyticAt_const.cpow analyticAt_id (ofReal_mem_slitPlane.mpr hx)).differentiableAt
      have hR : DifferentiableAt ℂ (fun z : ℂ => (Gamma (c + z))⁻¹) (n : ℂ) :=
        (differentiable_one_div_Gamma (c + n)).comp (n : ℂ) (differentiableAt_id.const_add _)
      change DifferentiableWithinAt ℂ (fun z => _ / _) _ _
      simp only [div_eq_mul_inv]
      exact ((hG.differentiableAt.mul hP).mul hR).differentiableWithinAt
    · have hEq : φ =ᶠ[𝓝 s] fun w => (w - n) * kernel c x w := by
        filter_upwards [eventually_ne_nhds h] with w hw
        have H := hφdiv hw
        rw [div_eq_iff (sub_ne_zero.mpr hw), mul_comm] at H
        exact H
      exact (((differentiableAt_id.sub_const _).mul
        (differentiableAt_kernel hx (hReg hs h))).congr_of_eventuallyEq hEq).differentiableWithinAt
  have hLine (r : ℝ) (hr : r ≠ n) :
      (fun t : ℝ => φ ((r : ℂ) + (t : ℂ) * I) / ((r : ℂ) + (t : ℂ) * I - n)) =
        fun t : ℝ => kernel c x ((r : ℂ) + (t : ℂ) * I) := by
    funext t
    exact hφdiv fun he => hr (by simpa [mul_re] using congrArg Complex.re he)
  have hH (T : ℝ) (hT : T ≠ 0) :
      (∫ t in u..v, φ ((t : ℂ) + (T : ℂ) * I) / ((t : ℂ) + (T : ℂ) * I - n)) =
        ∫ t in u..v, kernel c x ((t : ℂ) + (T : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun t _ => hφdiv fun he => ?_
    exact hT (by simpa [mul_im] using congrArg Complex.im he)
  obtain ⟨hTop, hBot⟩ := kernel_horizontal_decay (c := c) hx hu huv.le
  have hshift := BarnesResidue.vertical_shift (φ := φ) (p := (n : ℂ)) h₁ h₂ hφ
    (by rw [hLine u (shifted_line_ne_nat hρ₁ hρ₂ n n)]
        exact integrable_kernel_line hx hu (shifted_line_ne_nat hρ₁ hρ₂ n))
    (by rw [hLine v (shifted_line_ne_nat hρ₁ hρ₂ (n + 1) n)]
        exact integrable_kernel_line hx (hu.trans huv) (shifted_line_ne_nat hρ₁ hρ₂ (n + 1)))
    (hTop.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (hH T hT.ne').symm))
    (hBot.congr' (by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with T hT
      exact (hH T hT.ne).symm))
  rw [hLine u (shifted_line_ne_nat hρ₁ hρ₂ n n),
    hLine v (shifted_line_ne_nat hρ₁ hρ₂ (n + 1) n)] at hshift
  change lineIntegral c x v - lineIntegral c x u = _
  rw [hshift]
  simp only [φ, hGp, cpow_natCast, div_eq_mul_inv, mul_inv]
  ring

/-- Shift the line repeatedly and sum the crossed residues. -/
private theorem lineIntegral_eq_shift_add_sum {c : ℂ} {x ρ : ℝ} (hx : 0 < x)
    (hρ₀ : (1 - c.re) / 2 < ρ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 0) (N : ℕ) :
    lineIntegral c x ρ = lineIntegral c x (ρ + (N : ℝ)) +
      (2 * (π : ℂ)) * ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * (x : ℂ) ^ n /
        (n.factorial * Gamma (c + n)) := by
  induction N with
  | zero => simp only [Nat.cast_zero, add_zero, Finset.sum_range_zero, mul_zero]
  | succ N ih =>
    have h := lineIntegral_step hx hρ₀ hρ₁ hρ₂ N
    rw [Finset.sum_range_succ]
    linear_combination ih - h

/-- Unit translation identity for the Barnes kernel. -/
private theorem kernel_add_one {c s : ℂ} {x : ℝ} (hx : 0 < x)
    (hs : -1 < s.re) (hc : 0 < (c + s).re) :
    kernel c x (s + 1) = -(x : ℂ) * kernel c x s / ((s + 1) * (c + s)) := by
  have hs₀ : s + 1 ≠ 0 := by
    intro H
    have H' := congrArg Complex.re H
    simp only [add_re, one_re, zero_re] at H'
    linarith
  have hc₀ : c + s ≠ 0 := fun H => by simp only [H, zero_re, lt_irrefl] at hc
  have hΓ := Gamma_ne_zero_of_re_pos hc
  have hNum : Gamma (-s) = -(s + 1) * Gamma (-(s + 1)) := by
    rw [show -s = -(s + 1) + 1 by ring, Gamma_add_one _ (neg_ne_zero.mpr hs₀)]
  have hDen : Gamma (c + (s + 1)) = (c + s) * Gamma (c + s) := by
    rw [← add_assoc, Gamma_add_one _ hc₀]
  simp only [kernel, hNum, hDen, cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one]
  field_simp [hs₀, hc₀, hΓ]

/-- Norm recurrence for successive kernel shifts. -/
private theorem norm_kernel_shift_succ {c : ℂ} {x ρ : ℝ} (hx : 0 < x) (hc : 1 < c.re)
    (hρ : -1 / 2 < ρ) (n : ℕ) (t : ℝ) :
    ‖kernel c x (((ρ + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (4 * x / ((n : ℝ) + 1) ^ 2) * ‖kernel c x (((ρ + (n : ℝ) : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  let s := ((ρ + (n : ℝ) : ℝ) : ℂ) + (t : ℂ) * I
  have hs : s.re = ρ + n := by simp [s, mul_re]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h₁ : -1 < s.re := by rw [hs]; linarith only [hρ, hn]
  have h₂ : 0 < (c + s).re := by simp only [add_re, hs]; linarith
  have hE : (((ρ + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) + (t : ℂ) * I) = s + 1 := by
    dsimp only [s]
    push_cast
    ring
  have hA : ((n : ℝ) + 1) / 2 ≤ ‖s + 1‖ := by
    refine le_trans ?_ (re_le_norm (s + 1))
    simp only [add_re, one_re, hs]
    linarith
  have hB : ((n : ℝ) + 1) / 2 ≤ ‖c + s‖ := by
    refine le_trans ?_ (re_le_norm (c + s))
    simp only [add_re, hs]
    linarith
  have hP : ((n : ℝ) + 1) / 2 * (((n : ℝ) + 1) / 2) ≤ ‖s + 1‖ * ‖c + s‖ :=
    mul_le_mul hA hB (by positivity) (norm_nonneg _)
  rw [hE, kernel_add_one hx h₁ h₂]
  simp only [norm_div, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos hx]
  calc
    _ ≤ (x * ‖kernel c x s‖) / (((n : ℝ) + 1) / 2 * (((n : ℝ) + 1) / 2)) :=
      div_le_div₀ (by positivity) le_rfl (by positivity) hP
    _ = _ := by
      have hn₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn₁]
      ring

/-- Bound the kernel after finitely many shifts. -/
private theorem norm_kernel_shift_le {c : ℂ} {x ρ : ℝ} (hx : 0 < x) (hc : 1 < c.re)
    (hρ : -1 / 2 < ρ) (N : ℕ) (t : ℝ) :
    ‖kernel c x (((ρ + (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      ((4 * x) ^ N / (N.factorial : ℝ) ^ 2) * ‖kernel c x ((ρ : ℂ) + (t : ℂ) * I)‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    refine (norm_kernel_shift_succ hx hc hρ N t).trans ((mul_le_mul_of_nonneg_left ih
      (by positivity : 0 ≤ 4 * x / ((N : ℝ) + 1) ^ 2)).trans_eq ?_)
    simp only [pow_succ (4 * x), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow,
      div_eq_mul_inv, mul_inv]
    ring

/-- The translated vertical integral tends to zero. -/
private theorem tendsto_lineIntegral_shift_zero {c : ℂ} {x ρ : ℝ} (hx : 0 < x) (hc : 1 < c.re)
    (hρ₀ : (1 - c.re) / 2 < ρ) (hρ₁ : -1 / 2 < ρ) (hρ₂ : ρ < 0) :
    Tendsto (fun N : ℕ => lineIntegral c x (ρ + (N : ℝ))) atTop (𝓝 0) := by
  have hρ' : -1 < ρ := by linarith
  let f (t : ℝ) := kernel c x ((ρ : ℂ) + (t : ℂ) * I)
  have hf : Integrable f := integrable_kernel_line hx hρ₀
    (fun n => (hρ₂.trans_le (Nat.cast_nonneg n)).ne)
  have hM : 0 ≤ ∫ t : ℝ, ‖f t‖ := integral_nonneg fun _ => norm_nonneg _
  have hN (N : ℕ) : ‖lineIntegral c x (ρ + (N : ℝ))‖ ≤
      ((4 * x) ^ N / (N.factorial : ℝ)) * (∫ t : ℝ, ‖f t‖) := by
    have hI := integrable_kernel_line hx
      (hρ₀.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg N)))
      (shifted_line_ne_nat hρ' hρ₂ N)
    calc
      _ ≤ ∫ t : ℝ, ‖kernel c x (((ρ + (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ((4 * x) ^ N / (N.factorial : ℝ) ^ 2) * (∫ t : ℝ, ‖f t‖) := by
        rw [← integral_const_mul]
        exact integral_mono hI.norm (hf.norm.const_mul _) (norm_kernel_shift_le hx hc hρ₁ N)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hM
        have hFact : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) hN ?_
  simpa only [zero_mul] using
    (FloorSemiring.tendsto_pow_div_factorial_atTop (4 * x)).mul_const (∫ t : ℝ, ‖f t‖)

/-- Residue coefficients sum to the limit function. -/
private theorem hasSum_residue_coefficients (c : ℂ) (x : ℝ) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (x : ℂ) ^ n / (n.factorial * Gamma (c + n)))
      (regularizedHGFun (∅ : Multiset ℂ) {c} (-(x : ℂ))) := by
  have hr : (regularizedHGFunSeries (∅ : Multiset ℂ) {c}).radius = ⊤ :=
    radius_regularizedHGFunSeries_eq_top (by simp)
  have hp := (regularizedHGFunSeries (∅ : Multiset ℂ) {c}).hasFPowerSeriesOnBall
    (by rw [hr]; exact ENNReal.zero_lt_top)
  have hz : -(x : ℂ) ∈ Metric.eball (0 : ℂ)
      (regularizedHGFunSeries (∅ : Multiset ℂ) {c}).radius := by
    rw [hr]
    simp
  unfold regularizedHGFun
  apply (hp.hasSum_mul_pow hz).congr_fun
  intro n
  rw [neg_pow (x : ℂ)]
  simp only [regularizedHGFunCoeff, Multiset.empty_eq_zero, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, div_eq_mul_inv]
  ring

/-- The absolutely convergent vertical Barnes integral is the entire `₀F₁` series. -/
theorem integral_kernel_line_eq {c : ℂ} {x σ : ℝ} (hc : 1 < c.re) (hx : 0 < x)
    (hσ : (1 - c.re) / 2 < σ) (hσ₀ : σ < 0) :
    (∫ t : ℝ, kernel c x ((σ : ℂ) + (t : ℂ) * I)) =
      (2 * (π : ℂ)) * regularizedHGFun (∅ : Multiset ℂ) {c} (-(x : ℂ)) := by
  let r := max σ (-1 / 2)
  let ρ := r / 2
  have hr : r < 0 := max_lt hσ₀ (by norm_num)
  have hrr : r < ρ := by dsimp only [ρ]; linarith only [hr]
  have hσρ : σ < ρ := (le_max_left σ (-1 / 2)).trans_lt hrr
  have hρ₁ : -1 / 2 < ρ := (le_max_right σ (-1 / 2)).trans_lt hrr
  have hρ₂ : ρ < 0 := by dsimp only [ρ]; linarith
  have hρ₀ := hσ.trans hσρ
  have hreg {u : ℝ} (hu : u < 0) (n : ℕ) : u ≠ (n : ℝ) :=
    (hu.trans_le (Nat.cast_nonneg n)).ne
  have hStrip : DifferentiableOn ℂ (kernel c x) (re ⁻¹' Icc σ ρ) :=
    differentiableOn_kernel hx fun k hk => (hρ₂.not_ge ((Nat.cast_nonneg k).trans hk.2))
  obtain ⟨hTop, hBot⟩ := kernel_horizontal_decay (c := c) hx hσ hσρ.le
  have hMove : lineIntegral c x ρ = lineIntegral c x σ :=
    BarnesResidue.vertical_shift_of_differentiableOn hσρ hStrip
      (integrable_kernel_line hx hσ (hreg hσ₀)) (integrable_kernel_line hx hρ₀ (hreg hρ₂)) hTop hBot
  have hT := tendsto_lineIntegral_shift_zero hx hc hρ₀ hρ₁ hρ₂
  have hS := (hasSum_residue_coefficients c x).tendsto_sum_nat.const_mul (2 * (π : ℂ))
  have hLim := hT.add hS
  simp only [zero_add] at hLim
  have hConst : Tendsto (fun _ : ℕ => lineIntegral c x ρ) atTop
      (𝓝 ((2 * (π : ℂ)) * regularizedHGFun (∅ : Multiset ℂ) {c} (-(x : ℂ)))) :=
    hLim.congr fun N => (lineIntegral_eq_shift_add_sum hx hρ₀ (by linarith) hρ₂ N).symm
  exact hMove.symm.trans (tendsto_nhds_unique tendsto_const_nhds hConst)

/-- Express the difference of line integrals using interval integrals. -/
private theorem integral_sub_intervalIntegral {f : ℝ → ℂ} (hi : Integrable f) (T : ℝ) :
    (∫ t : ℝ, f t) - (∫ t in -T..T, f t) =
      (∫ t in Iio (-T), f t) + ∫ t in Ioi T, f t := by
  have hmid := intervalIntegral.integral_Iio_sub_Iio'
    (hi.integrableOn (s := Iio T)) (hi.integrableOn (s := Iio (-T)))
  have hfull := intervalIntegral.integral_Iic_add_Ioi
    (hi.integrableOn (s := Iic T)) (hi.integrableOn (s := Ioi T))
  rw [integral_Iic_eq_integral_Iio] at hfull
  linear_combination -hfull + hmid

/-- The symmetric truncations converge locally uniformly in the negative real argument. -/
theorem tendstoLocallyUniformlyOn_kernel_truncation {c : ℂ} {σ : ℝ} (A : ℂ)
    (hσ : (1 - c.re) / 2 < σ) (hσ₀ : σ < 0) :
    TendstoLocallyUniformlyOn
      (fun T : ℝ => fun z : ℝ => A * ∫ t in -T..T, kernel c (-z) ((σ : ℂ) + (t : ℂ) * I))
      (fun z : ℝ => A * ∫ t : ℝ, kernel c (-z) ((σ : ℂ) + (t : ℂ) * I)) atTop (Iio 0) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Iio).mpr fun K hKsub hK => ?_
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_cases hk : K.Nonempty
  swap
  · exact Eventually.of_forall fun _ _ h => (hk ⟨_, h⟩).elim
  have hx {z : ℝ} (hz : z ∈ K) : 0 < -z := neg_pos.mpr (hKsub hz)
  have hpow : ContinuousOn (fun z : ℝ => (-z) ^ σ) K :=
    continuous_neg.continuousOn.rpow_const fun _ hz => Or.inl (hx hz).ne'
  obtain ⟨z₀, _, hmax⟩ := hK.exists_isMaxOn hk hpow
  let B (t : ℝ) := gammaRatio c ((σ : ℂ) + (t : ℂ) * I)
  let g (t : ℝ) := (‖A‖ * (-z₀) ^ σ) * ‖B t‖
  have hreg (n : ℕ) : σ ≠ (n : ℝ) := (hσ₀.trans_le (Nat.cast_nonneg n)).ne
  have hB : Integrable B := by
    simpa only [B, kernel, gammaRatio, ofReal_one, one_cpow, mul_one] using
      integrable_kernel_line (c := c) one_pos hσ hreg
  have hg : Integrable g := hB.norm.const_mul _
  have hTail := (tendsto_integral_Iio_zero (f := g) (μ := volume)
    (tendsto_neg_atTop_atBot : Tendsto (fun T : ℝ => -T) atTop atBot)).add
      (tendsto_integral_Ioi_zero (f := g) (μ := volume) tendsto_id)
  rw [zero_add] at hTail
  filter_upwards [hTail.eventually_lt_const hε] with T hT
  intro z hz
  let f (t : ℝ) := A * kernel c (-z) ((σ : ℂ) + (t : ℂ) * I)
  have hf : Integrable f := (integrable_kernel_line (c := c) (hx hz) hσ hreg).const_mul A
  have hFg (S : Set ℝ) (hS : MeasurableSet S) : ‖∫ t in S, f t‖ ≤ ∫ t in S, g t := by
    refine (norm_integral_le_integral_norm _).trans ?_
    apply setIntegral_mono_on hf.norm.integrableOn hg.integrableOn hS
    intro t _
    have hRe : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp [mul_re]
    calc
      _ = (‖A‖ * (-z) ^ σ) * ‖B t‖ := by
        simp only [f, norm_mul, norm_kernel _ (hx hz), hRe, B, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmax hz) (norm_nonneg A)) (norm_nonneg _)
  change dist (A * ∫ t : ℝ, kernel c (-z) ((σ : ℂ) + (t : ℂ) * I))
    (A * ∫ t in -T..T, kernel c (-z) ((σ : ℂ) + (t : ℂ) * I)) < ε
  rw [dist_eq_norm, ← integral_const_mul, ← intervalIntegral.integral_const_mul]
  change ‖(∫ t : ℝ, f t) - ∫ t in -T..T, f t‖ < ε
  rw [integral_sub_intervalIntegral hf]
  exact ((norm_add_le _ _).trans
    (add_le_add (hFg _ measurableSet_Iio) (hFg _ measurableSet_Ioi))).trans_lt hT

end DLMF.Hypergeometric.BarnesLimitFunction
