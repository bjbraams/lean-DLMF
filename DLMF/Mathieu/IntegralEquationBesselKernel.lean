/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all DLMF.Mathieu.IntegralEquationKernels
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Mathieu.Properties.Eigenfunctions
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bessel kernels for Mathieu's integral equations

The full integral solves the same equation as the eigenfunction. Integrating as far as
the line \(t=L-x\), where the kernel is \(1\), determines its normalization by a Wronskian.
-/

noncomputable section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology Real Interval

namespace DLMF.Mathieu

/-- Differentiate a jointly continuous kernel along the moving upper endpoint \(L-x\). -/
private theorem hasDerivAt_integral_sub_kernel {K Kz : ℂ → ℝ → ℂ}
    (hK : ∀ z t, HasDerivAt (fun z => K z t) (Kz z t) z)
    (hc : Continuous fun p : ℂ × ℝ => K p.1 p.2)
    (hcz : Continuous fun p : ℂ × ℝ => Kz p.1 p.2) (L x₀ : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..L - x, K x t)
      ((∫ t in (0 : ℝ)..L - x₀, Kz x₀ t) - K x₀ (L - x₀)) x₀ := by
  let b := L - x₀
  let H (x : ℝ) := ∫ t in b..L - x, K x t - K x₀ b
  have hcK (z : ℂ) : Continuous (K z) := hc.comp (Continuous.prodMk_right z)
  have hH : HasDerivAt H 0 x₀ := by
    apply HasDerivAt.of_isLittleO
    have H₀ : H x₀ = 0 := intervalIntegral.integral_same
    simp only [H₀, sub_zero, smul_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hKδ⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hc.continuousAt (x := ((x₀ : ℂ), b))).eventually
        (Metric.ball_mem_nhds (K x₀ b) hε))
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    have hΔ : |x - x₀| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at hx
    have hlen : |L - x - b| = |x - x₀| := by
      rw [show L - x - b = -(x - x₀) by dsimp [b]; ring, abs_neg]
    calc
      ‖H x‖ ≤ ε * |L - x - b| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        have hdist : |t - b| ≤ |x - x₀| := by
          rw [← hlen]
          rcases mem_uIcc.mp (uIoc_subset_uIcc ht) with h | h
          · rw [abs_of_nonneg (sub_nonneg.mpr h.1),
              abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
            linarith [h.2]
          · rw [abs_of_nonpos (sub_nonpos.mpr h.2),
              abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
            linarith [h.1]
        have hp : ((x : ℂ), t) ∈ Metric.ball ((x₀ : ℂ), b) δ := by
          rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, ← ofReal_sub, norm_real,
            Real.norm_eq_abs, Real.dist_eq, max_lt_iff]
          exact ⟨hΔ, hdist.trans_lt hΔ⟩
        rw [← dist_eq_norm]
        exact (hKδ ((x : ℂ), t) hp).le
      _ = ε * ‖x - x₀‖ := by rw [hlen, Real.norm_eq_abs]
  have hfixed := (hasDerivAt_intervalIntegral_of_continuous_kernel (a := 0) (b := b)
    hK hc hcz (x₀ : ℂ)).comp_ofReal
  have hlin : HasDerivAt (fun x : ℝ => (x₀ - x) • K x₀ b) (-(K x₀ b)) x₀ := by
    simpa only [neg_one_smul] using ((hasDerivAt_id' x₀).const_sub x₀).smul_const (K x₀ b)
  refine ((hfixed.add hH).add hlin).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · refine Eventually.of_forall fun x => ?_
    change (∫ t in (0 : ℝ)..L - x, K x t) =
      (∫ t in (0 : ℝ)..b, K x t) + H x + (x₀ - x) • K x₀ b
    dsimp only [H]
    rw [intervalIntegral.integral_sub ((hcK _).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const,
      show L - x - b = x₀ - x by dsimp [b]; ring]
    rw [add_assoc, sub_add_cancel,
      intervalIntegral.integral_add_adjacent_intervals
        ((hcK _).intervalIntegrable _ _) ((hcK _).intervalIntegrable _ _)]
  · rw [add_zero, sub_eq_add_neg]

/-- The integral to the line \(t=L-x\) has value \(f(0)w_{\rm II}(L)\) at zero. -/
private theorem integral_kernel_at_zero {a q : ℂ} {L : ℝ}
    {K Kz Kzz Kt Ktt : ℂ → ℝ → ℂ} {f f' : ℝ → ℂ}
    (hz : ∀ z t, HasDerivAt (fun z => K z t) (Kz z t) z)
    (hzz : ∀ z t, HasDerivAt (fun z => Kz z t) (Kzz z t) z)
    (ht : ∀ z t, HasDerivAt (fun t => K z t) (Kt z t) t)
    (htt : ∀ z t, HasDerivAt (fun t => Kt z t) (Ktt z t) t)
    (hc : Continuous fun p : ℂ × ℝ => K p.1 p.2)
    (hcz : Continuous fun p : ℂ × ℝ => Kz p.1 p.2)
    (hczz : Continuous fun p : ℂ × ℝ => Kzz p.1 p.2)
    (hctt : ∀ z, Continuous (Ktt z))
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, HasDerivAt f' ((2 * q * cos (2 * (t : ℂ)) - a) * f t) t)
    (hpde : ∀ z t, Kzz z t - 2 * q * cos (2 * z) * K z t =
      Ktt z t - 2 * q * cos (2 * (t : ℂ)) * K z t)
    (hvalue : ∀ x : ℝ, K x (L - x) = 1)
    (hedge : ∀ x : ℝ, Kz x (L - x) = Kt x (L - x))
    (hleft : ∀ x : ℝ, Kt x 0 * f 0 - K x 0 * f' 0 = 0) :
    (∫ t in (0 : ℝ)..L, K 0 t * f t) = mathieuWII a q L * f 0 := by
  let V (x : ℝ) := ∫ t in (0 : ℝ)..L - x, K x t * f t
  let V' (x : ℝ) := (∫ t in (0 : ℝ)..L - x, Kz x t * f t) - f (L - x)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hV (x : ℝ) : HasDerivAt V (V' x) x := by
    have H := hasDerivAt_integral_sub_kernel (K := fun z t => K z t * f t)
      (Kz := fun z t => Kz z t * f t)
      (fun z t => (hz z t).mul_const _) (hc.mul (hfc.comp continuous_snd))
      (hcz.mul (hfc.comp continuous_snd)) L x
    simpa only [hvalue, one_mul, V, V'] using H
  have hV' (x : ℝ) : HasDerivAt V' ((2 * q * cos (2 * (x : ℂ)) - a) * V x) x := by
    have H := hasDerivAt_integral_sub_kernel (K := fun z t => Kz z t * f t)
      (Kz := fun z t => Kzz z t * f t)
      (fun z t => (hzz z t).mul_const _) (hcz.mul (hfc.comp continuous_snd))
      (hczz.mul (hfc.comp continuous_snd)) L x
    have hfx : HasDerivAt (fun y : ℝ => f (L - y)) (-(f' (L - x))) x := by
      change HasDerivAt (f ∘ (L - ·)) (-(f' (L - x))) x
      simpa only [neg_one_smul] using
        (hf (L - x)).scomp x ((hasDerivAt_id' x).const_sub L)
    refine (H.sub hfx).congr_deriv ?_
    let b := L - x
    let A (t : ℝ) := 2 * q * cos (2 * (t : ℂ)) - a
    have hcd : Continuous A := by dsimp only [A]; fun_prop
    have hcK : Continuous (K x) := hc.comp (Continuous.prodMk_right _)
    have hcKzz : Continuous (Kzz x) := hczz.comp (Continuous.prodMk_right _)
    have hbd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
      (f := fun t => Kt x t * f t - K x t * f' t)
      (f' := fun t => Ktt x t * f t - K x t * (A t * f t))
      (fun t _ => by
        have H := ((htt x t).mul (hf t)).sub ((ht x t).mul (hf' t))
        exact H.congr_deriv (by dsimp only [A]; ring))
      ((((hctt x).mul hfc).sub (hcK.mul (hcd.mul hfc))).intervalIntegrable 0 b)
    have he (t : ℝ) :
        Kzz x t * f t - A x * (K x t * f t) =
          Ktt x t * f t - K x t * (A t * f t) := by
      dsimp only [A]
      linear_combination f t * hpde x t
    have hi : (∫ t in (0 : ℝ)..b, Kzz x t * f t - A x * (K x t * f t)) =
        (∫ t in (0 : ℝ)..b, Kzz x t * f t) - A x * ∫ t in (0 : ℝ)..b, K x t * f t := by
      rw [intervalIntegral.integral_sub (f := fun t => Kzz x t * f t)
        (g := fun t => A x * (K x t * f t))
        ((hcKzz.mul hfc).intervalIntegrable 0 b)
        (((hcK.mul hfc).const_mul (A x)).intervalIntegrable 0 b),
        intervalIntegral.integral_const_mul]
    simp_rw [he] at hi
    rw [hbd, hleft, sub_zero] at hi
    change (∫ t in (0 : ℝ)..b, Kzz x t * f t) - Kz x b * f b - (-(f' b)) = A x * V x
    rw [hedge]
    have hv : V x = ∫ t in (0 : ℝ)..b, K x t * f t := rfl
    rw [hv]
    simp only [b, hvalue, one_mul] at hi
    linear_combination -hi
  let w (x : ℝ) := mathieuWII a q x
  let w' (x : ℝ) := deriv (mathieuWII a q) x
  have hw (x : ℝ) : HasDerivAt w (w' x) x :=
    (((mathieuWII_spec a q).1.differentiable (x : ℂ)).hasDerivAt).comp_ofReal
  have hw' (x : ℝ) : HasDerivAt w'
      ((2 * q * cos (2 * (x : ℂ)) - a) * w x) x :=
    ((mathieuWII_spec a q).1.hasDerivAt_deriv (x : ℂ)).comp_ofReal
  let W (x : ℝ) := w x * V' x - w' x * V x
  have hW (x : ℝ) : HasDerivAt W 0 x :=
    (((hw x).mul (hV' x)).sub ((hw' x).mul (hV x))).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun x => (hW x).differentiableAt)
    (fun x => (hW x).deriv) 0 L
  have hv0 : V 0 = ∫ t in (0 : ℝ)..L, K 0 t * f t := by simp [V]
  have hvL : V L = 0 := by simp [V]
  have hv'L : V' L = -f 0 := by simp [V']
  have hw0 : w 0 = 0 := by simpa only [w, ofReal_zero] using mathieuWII_apply_zero a q
  have hw'0 : w' 0 = 1 := by simpa only [w', ofReal_zero] using deriv_mathieuWII_apply_zero a q
  change w 0 * V' 0 - w' 0 * V 0 = w L * V' L - w' L * V L at hconst
  rw [hw0, hw'0, hv0, hvL, hv'L] at hconst
  change (∫ t in (0 : ℝ)..L, K 0 t * f t) = w L * f 0
  linear_combination -hconst


/-- Regularized ₀F₁ series for the Bessel kernel. -/
private def besselKernelSeries (c : ℂ) : ℂ → ℂ := regularizedHGFun (∅ : Multiset ℂ) {c}

/-- Differentiation shifts the lower kernel parameter by one. -/
private theorem hasDerivAt_besselKernelSeries (c w : ℂ) :
    HasDerivAt (besselKernelSeries c) (besselKernelSeries (c + 1) w) w :=
  DLMF.Bessel.hasDerivAt_regularized0F1 c w

/-- Continuity of the Bessel kernel series. -/
private theorem continuous_besselKernelSeries (c : ℂ) : Continuous (besselKernelSeries c) :=
  continuous_iff_continuousAt.2 fun w => (hasDerivAt_besselKernelSeries c w).continuousAt

/-- The kernel with parameter one takes value one at zero. -/
private theorem besselKernelSeries_one_zero : besselKernelSeries 1 0 = 1 := by
  rw [besselKernelSeries, DLMF.Bessel.regularized0F1_eq_tsum, tsum_eq_single 0]
  · simp [Gamma_one]
  · intro n hn
    simp [zero_pow hn]

/-- Represent the order zero Bessel function by the kernel series. -/
private theorem besselJ_zero_eq_besselKernelSeries (z : ℂ) :
    besselJ 0 z = besselKernelSeries 1 (-(z ^ 2 / 4)) := by
  rw [Bessel.besselJ_eq_regularized, cpow_zero, one_mul, zero_add, besselKernelSeries]

/-- Squaring the principal complex square root recovers its argument. -/
private theorem sq_cpow_half (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by
  rw [← Complex.cpow_ofNat_mul, show (2 : ℂ) * (1 / 2) = 1 by ring, cpow_one]

/-- Express the kernel with parameter one by the Bessel function of order zero. -/
private theorem besselKernelSeries_eq_besselJ (w : ℂ) :
    besselKernelSeries 1 (-w) = besselJ 0 (2 * w ^ (1 / 2 : ℂ)) := by
  rw [besselJ_zero_eq_besselKernelSeries, mul_pow, sq_cpow_half]
  congr 2
  ring

/-- Bessel kernel criterion in the variable \(u\) of the entire \( {}_0F_1 \) series. -/
private theorem integral_besselKernelSeries_mathieuCe (n : ℕ) (q : ℝ) (L : ℝ)
    {u uz uzz ut utt : ℂ → ℝ → ℂ}
    (huz : ∀ z t, HasDerivAt (fun z => u z t) (uz z t) z)
    (huzz : ∀ z t, HasDerivAt (fun z => uz z t) (uzz z t) z)
    (hut : ∀ z t, HasDerivAt (fun t => u z t) (ut z t) t)
    (hutt : ∀ z t, HasDerivAt (fun t => ut z t) (utt z t) t)
    (hc : Continuous fun p : ℂ × ℝ => u p.1 p.2)
    (hcz : Continuous fun p : ℂ × ℝ => uz p.1 p.2)
    (hczz : Continuous fun p : ℂ × ℝ => uzz p.1 p.2)
    (hct : Continuous fun p : ℂ × ℝ => ut p.1 p.2)
    (hctt : Continuous fun p : ℂ × ℝ => utt p.1 p.2)
    (hsquares : ∀ z t, uz z t ^ 2 - ut z t ^ 2 = 2 * q *
      (cos (2 * z) - cos (2 * (t : ℂ))) * u z t)
    (hsecond : ∀ z t, uzz z t - utt z t = 2 * q * (cos (2 * z) - cos (2 * (t : ℂ))))
    (heven : ∀ z t, u (-z) t = u z t)
    (hvalue : ∀ x : ℝ, u x (L - x) = 0)
    (hedge : ∀ x : ℝ, uz x (L - x) = ut x (L - x))
    (hleft : ∀ z, ut z 0 = 0) (hright : ∀ z, ut z L = 0)
    (hNeumann : deriv (fun z => mathieuCe n z q) L = 0) (z : ℂ) :
    (∫ t in (0 : ℝ)..L, besselKernelSeries 1 (u z t) * mathieuCe n t q) =
      mathieuWII (mathieuA n q) q L * mathieuCe n z q := by
  let Φ := besselKernelSeries 1
  let Φ' := besselKernelSeries (1 + 1)
  let Φ'' := besselKernelSeries (1 + 1 + 1)
  let K (z : ℂ) (t : ℝ) := Φ (u z t)
  let Kz (z : ℂ) (t : ℝ) := Φ' (u z t) * uz z t
  let Kzz (z : ℂ) (t : ℝ) := Φ'' (u z t) * uz z t * uz z t + Φ' (u z t) * uzz z t
  let Kt (z : ℂ) (t : ℝ) := Φ' (u z t) * ut z t
  let Ktt (z : ℂ) (t : ℝ) := Φ'' (u z t) * ut z t * ut z t + Φ' (u z t) * utt z t
  have hΦ : ∀ w, HasDerivAt Φ (Φ' w) w := hasDerivAt_besselKernelSeries 1
  have hΦ' : ∀ w, HasDerivAt Φ' (Φ'' w) w := hasDerivAt_besselKernelSeries (1 + 1)
  have hcΦ : Continuous Φ := continuous_besselKernelSeries 1
  have hcΦ' : Continuous Φ' := continuous_besselKernelSeries (1 + 1)
  have hcΦ'' : Continuous Φ'' := continuous_besselKernelSeries (1 + 1 + 1)
  have hz (z t) : HasDerivAt (fun z => K z t) (Kz z t) z :=
    (hΦ _).comp z (huz z t)
  have hzz (z t) : HasDerivAt (fun z => Kz z t) (Kzz z t) z :=
    ((hΦ' _).comp z (huz z t) |>.mul (huzz z t))
  have ht (z t) : HasDerivAt (fun t => K z t) (Kt z t) t :=
    (hΦ _).comp t (hut z t)
  have htt (z t) : HasDerivAt (fun t => Kt z t) (Ktt z t) t :=
    ((hΦ' _).comp t (hut z t) |>.mul (hutt z t))
  have hcK : Continuous fun p : ℂ × ℝ => K p.1 p.2 := hcΦ.comp hc
  have hcKz : Continuous fun p : ℂ × ℝ => Kz p.1 p.2 := (hcΦ'.comp hc).mul hcz
  have hcKzz : Continuous fun p : ℂ × ℝ => Kzz p.1 p.2 :=
    (((hcΦ''.comp hc).mul hcz).mul hcz).add ((hcΦ'.comp hc).mul hczz)
  have hcKtt (z : ℂ) : Continuous (Ktt z) :=
    ((((hcΦ''.comp hc).mul hct).mul hct).add ((hcΦ'.comp hc).mul hctt)).comp
      (Continuous.prodMk_right z)
  have hpde (z : ℂ) (t : ℝ) :
      Kzz z t - 2 * q * cos (2 * z) * K z t =
        Ktt z t - 2 * q * cos (2 * (t : ℂ)) * K z t := by
    have H := DLMF.Bessel.regularized0F1_contiguous 1 (u z t)
    change Φ (u z t) = 1 * Φ' (u z t) + u z t * Φ'' (u z t) at H
    dsimp only [K, Kzz, Ktt]
    linear_combination Φ'' (u z t) * hsquares z t + Φ' (u z t) * hsecond z t -
      2 * q * (cos (2 * z) - cos (2 * (t : ℂ))) * H
  have hKt0 (z : ℂ) : Kt z 0 = 0 := by simp only [Kt, hleft, mul_zero]
  have hKtL (z : ℂ) : Kt z L = 0 := by simp only [Kt, hright, mul_zero]
  have hG := isMathieuSolution_intervalIntegral_kernel (α := 0) (β := L)
    hz hzz ht htt hcK hcKz hcKzz hcKtt (hasDerivAt_mathieuCe_ofReal n q)
    (hasDerivAt_deriv_mathieuCe_ofReal n q) hpde (fun z => by
      simp only [hKt0, hKtL, hNeumann, ofReal_zero, deriv_mathieuCe_zero,
        mul_zero, zero_mul, sub_zero])
  have hev (z : ℂ) : (∫ t in (0 : ℝ)..L, K (-z) t * mathieuCe n t q) =
      ∫ t in (0 : ℝ)..L, K z t * mathieuCe n t q := by
    simp only [K, heven]
  have H := eq_mul_mathieuCe_of_even hG hev z
  have hnorm := integral_kernel_at_zero (L := L) hz hzz ht htt hcK hcKz hcKzz hcKtt
    (hasDerivAt_mathieuCe_ofReal n q) (hasDerivAt_deriv_mathieuCe_ofReal n q) hpde
    (fun x => by simp only [K, hvalue, Φ, besselKernelSeries_one_zero])
    (fun x => by simp only [Kz, Kt, hedge]) (fun x => by
      simp only [hKt0, ofReal_zero, deriv_mathieuCe_zero, zero_mul, mul_zero, sub_zero])
  have h0 : mathieuCe n 0 q ≠ 0 := by
    rw [mathieuCe_zero]
    exact ofReal_ne_zero.mpr (mathieuCeZero_pos n q).ne'
  rw [hnorm, ofReal_zero, mul_div_cancel_right₀ _ h0] at H
  exact H


/-- Bessel integral identity for even indexed Mathieu cosine modes. -/
private theorem integral_besselJ_mathieuCe_even_of_kernel (n : ℕ) (q : ℝ) (ζ : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, besselJ 0
        (2 * ((q : ℂ) * ((Real.cos t : ℂ) ^ 2 - sin ζ ^ 2)) ^ (1 / 2 : ℂ)) *
        mathieuCe (2 * n) t q =
      mathieuWII (mathieuA (2 * n) q) q (π / 2) * mathieuCe (2 * n) ζ q := by
  let u (z : ℂ) (t : ℝ) := (q : ℂ) * (sin z ^ 2 - (Real.cos t : ℂ) ^ 2)
  let uz (z : ℂ) (_t : ℝ) := 2 * (q : ℂ) * sin z * cos z
  let uzz (z : ℂ) (_t : ℝ) := 2 * (q : ℂ) * (cos z ^ 2 - sin z ^ 2)
  let ut (_z : ℂ) (t : ℝ) := 2 * (q : ℂ) * (Real.cos t : ℂ) * (Real.sin t : ℂ)
  let utt (_z : ℂ) (t : ℝ) := 2 * (q : ℂ) * ((Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2)
  have H := integral_besselKernelSeries_mathieuCe (2 * n) q (π / 2)
    (u := u) (uz := uz) (uzz := uzz) (ut := ut) (utt := utt)
    (fun z t => by
      convert (((Complex.hasDerivAt_sin z).pow 2).sub_const ((Real.cos t : ℂ) ^ 2)
        |>.const_mul (q : ℂ)) using 1
      simp only [uz, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring)
    (fun z t => by
      have hd := ((Complex.hasDerivAt_sin z).mul (Complex.hasDerivAt_cos z)).const_mul
        (2 * (q : ℂ))
      have he : (fun y => (2 * (q : ℂ)) * (sin * cos) y) = fun y => uz y t := by
        funext y
        simp only [uz, Pi.mul_apply, mul_assoc]
      rw [he] at hd
      exact hd.congr_deriv (by dsimp only [uzz, Pi.mul_apply]; ring))
    (fun z t => by
      convert ((hasDerivAt_ofReal_cos t).pow 2).const_sub (sin z ^ 2)
        |>.const_mul (q : ℂ) using 1
      simp only [ut, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring)
    (fun z t => by
      have hd := ((hasDerivAt_ofReal_cos t).mul (hasDerivAt_ofReal_sin t)).const_mul
        (2 * (q : ℂ))
      have he : (fun y : ℝ => (2 * (q : ℂ)) *
          ((fun y : ℝ => (Real.cos y : ℂ)) * (fun y : ℝ => (Real.sin y : ℂ))) y) =
            fun y => ut z y := by
        funext y
        simp only [ut, Pi.mul_apply, mul_assoc]
      rw [he] at hd
      exact hd.congr_deriv (by dsimp only [utt]; ring))
    (by dsimp only [u]; fun_prop) (by dsimp only [uz]; fun_prop)
    (by dsimp only [uzz]; fun_prop) (by dsimp only [ut]; fun_prop)
    (by dsimp only [utt]; fun_prop)
    (fun z t => by
      rw [Complex.cos_two_mul, Complex.cos_two_mul, ← ofReal_cos]
      have ht := Complex.sin_sq_add_cos_sq (t : ℂ)
      rw [← ofReal_sin, ← ofReal_cos] at ht
      dsimp only [u, uz, ut]
      linear_combination 4 * (q : ℂ) ^ 2 * (Real.cos t : ℂ) ^ 2 *
        (Complex.sin_sq_add_cos_sq z - ht))
    (fun z t => by
      rw [Complex.cos_two_mul', Complex.cos_two_mul', ← ofReal_cos, ← ofReal_sin]
      dsimp only [uzz, utt]
      ring)
    (fun z t => by simp only [u, Complex.sin_neg, neg_sq])
    (fun x => by
      dsimp only [u]
      rw [Real.cos_pi_div_two_sub, ofReal_sin, sub_self, mul_zero])
    (fun x => by
      dsimp only [uz, ut]
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ofReal_sin, ofReal_cos])
    (fun _ => by simp only [ut, Real.sin_zero, ofReal_zero, mul_zero])
    (fun _ => by simp only [ut, Real.cos_pi_div_two, ofReal_zero, mul_zero, zero_mul])
    (deriv_mathieuCe_even_pi_div_two n q) ζ
  rw [ofReal_div, ofReal_ofNat] at H
  rw [← H]
  congr 1
  funext t
  rw [← besselKernelSeries_eq_besselJ]
  have h (t : ℝ) : -((q : ℂ) * ((Real.cos t : ℂ) ^ 2 - sin ζ ^ 2)) = u ζ t := by
    dsimp only [u]
    ring
  rw [h]

/-- The derivative of the Mathieu cosine vanishes at π. -/
private theorem deriv_mathieuCe_pi (n : ℕ) (q : ℝ) :
    deriv (fun z => mathieuCe n z q) (π : ℂ) = 0 := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · rw [hm]
    have H := deriv_comp_add_const (fun z => mathieuCe (2 * m) z q) (π : ℂ) (0 : ℂ)
    rw [funext (fun z => mathieuCe_even_add_pi m z q), zero_add, deriv_mathieuCe_zero] at H
    exact H.symm
  · rw [hm]
    have H := deriv_comp_add_const (fun z => mathieuCe (2 * m + 1) z q) (π : ℂ) (0 : ℂ)
    have hd := (isMathieuSolution_mathieuCe (2 * m + 1) q).differentiable 0
    have hneg := hd.hasDerivAt.neg.deriv
    rw [deriv_mathieuCe_zero, neg_zero] at hneg
    have he : (-fun z : ℂ => mathieuCe (2 * m + 1) z q) =
        fun z => -mathieuCe (2 * m + 1) z q := by
      funext z
      simp only [Pi.neg_apply]
    rw [he] at hneg
    rw [funext (fun z => mathieuCe_odd_add_pi m z q), zero_add, hneg] at H
    exact H.symm

/-- Deduce the Mathieu cosine integral formula from the Bessel kernel. -/
private theorem integral_besselJ_mathieuCe_of_kernel (n : ℕ) (q : ℝ) (ζ : ℂ) :
    ∫ t in (0 : ℝ)..π, besselJ 0
        (2 * (q : ℂ) ^ (1 / 2 : ℂ) * (Real.cos t + cos ζ)) * mathieuCe n t q =
      mathieuWII (mathieuA n q) q π * mathieuCe n ζ q := by
  let u (z : ℂ) (t : ℝ) := -(q : ℂ) * (cos z + (Real.cos t : ℂ)) ^ 2
  let uz (z : ℂ) (t : ℝ) := 2 * (q : ℂ) * (cos z + (Real.cos t : ℂ)) * sin z
  let uzz (z : ℂ) (t : ℝ) := 2 * (q : ℂ) *
    ((cos z + (Real.cos t : ℂ)) * cos z - sin z ^ 2)
  let ut (z : ℂ) (t : ℝ) := 2 * (q : ℂ) * (cos z + (Real.cos t : ℂ)) * (Real.sin t : ℂ)
  let utt (z : ℂ) (t : ℝ) := 2 * (q : ℂ) *
    ((cos z + (Real.cos t : ℂ)) * (Real.cos t : ℂ) - (Real.sin t : ℂ) ^ 2)
  have H := integral_besselKernelSeries_mathieuCe n q π
    (u := u) (uz := uz) (uzz := uzz) (ut := ut) (utt := utt)
    (fun z t => by
      convert (((Complex.hasDerivAt_cos z).add_const (Real.cos t : ℂ)).pow 2)
        |>.const_mul (-(q : ℂ)) using 1
      simp only [uz, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring)
    (fun z t => by
      convert (((Complex.hasDerivAt_cos z).add_const (Real.cos t : ℂ)).mul
        (Complex.hasDerivAt_sin z)).const_mul (2 * (q : ℂ)) using 1
      · funext y
        simp only [uz, Pi.mul_apply]
        ring
      · dsimp only [uzz]
        ring)
    (fun z t => by
      convert (((hasDerivAt_ofReal_cos t).const_add (cos z)).pow 2)
        |>.const_mul (-(q : ℂ)) using 1
      simp only [ut, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring)
    (fun z t => by
      convert (((hasDerivAt_ofReal_cos t).const_add (cos z)).mul
        (hasDerivAt_ofReal_sin t)).const_mul (2 * (q : ℂ)) using 1
      · funext y
        simp only [ut, Pi.mul_apply]
        ring
      · dsimp only [utt]
        ring)
    (by dsimp only [u]; fun_prop) (by dsimp only [uz]; fun_prop)
    (by dsimp only [uzz]; fun_prop) (by dsimp only [ut]; fun_prop)
    (by dsimp only [utt]; fun_prop)
    (fun z t => by
      rw [Complex.cos_two_mul, Complex.cos_two_mul, ← ofReal_cos]
      have ht := Complex.sin_sq_add_cos_sq (t : ℂ)
      rw [← ofReal_sin, ← ofReal_cos] at ht
      dsimp only [u, uz, ut]
      linear_combination 4 * (q : ℂ) ^ 2 * (cos z + (Real.cos t : ℂ)) ^ 2 *
        (Complex.sin_sq_add_cos_sq z - ht))
    (fun z t => by
      rw [Complex.cos_two_mul', Complex.cos_two_mul', ← ofReal_cos, ← ofReal_sin]
      dsimp only [uzz, utt]
      ring)
    (fun z t => by simp only [u, Complex.cos_neg])
    (fun x => by
      have ht : (Real.cos (π - x) : ℂ) = -cos (x : ℂ) := by
        rw [Real.cos_pi_sub, ofReal_neg, ofReal_cos]
      dsimp only [u]
      rw [ht, add_neg_cancel, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
    (fun x => by
      have ht : (Real.cos (π - x) : ℂ) = -cos (x : ℂ) := by
        rw [Real.cos_pi_sub, ofReal_neg, ofReal_cos]
      dsimp only [uz, ut]
      rw [ht, add_neg_cancel, mul_zero, zero_mul, zero_mul])
    (fun _ => by simp only [ut, Real.sin_zero, ofReal_zero, mul_zero])
    (fun _ => by simp only [ut, Real.sin_pi, ofReal_zero, mul_zero])
    (by simpa only using deriv_mathieuCe_pi n q) ζ
  rw [← H]
  congr 1
  funext t
  rw [besselJ_zero_eq_besselKernelSeries, mul_pow, mul_pow, sq_cpow_half]
  dsimp only [u]
  congr 3
  ring

end DLMF.Mathieu
