/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Bessel
public import DLMF.Airy.Framework
import DLMF.Airy.Integrals.StieltjesRepresentation
import DLMF.Airy.Integrals.RepeatedTailTools
import DLMF.Core.PrincipalValue
import DLMF.Airy.Integrals.PrimitivesAndLaplace
import DLMF.Bessel.KMellin
import DLMFMathlib.Analysis.Integral.PrincipalValue
import TauCeti.Analysis.SpecialFunctions.Gamma.Multiplication
import DLMF.Airy.Basic.Properties
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Airy Mellin and Stieltjes transforms and repeated tails

The Mellin transform uses the Bessel K moment and Gamma multiplication.
The Stieltjes results include convergence of the symmetric principal value
of the `Bi` representation. The repeated-tail results use the horizontal
Airy moments (DLMF 9.10.17–9.10.22).
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology

open DLMF.Core

namespace DLMF.Airy

/-- On `(0, ∞)`, `t^{α-1} Ai(t) = (π√3)⁻¹ t^{(α+½)-1} K_{1/3}((2/3) t^{3/2})` (DLMF 9.6.2). -/
theorem airyMel_integrand {α : ℂ} {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (α - 1) * airyAi t = ((π⁻¹ * (Real.sqrt 3)⁻¹ : ℝ) : ℂ) •
      ((t : ℂ) ^ ((α + 1 / 2) - 1) •
        (fun u : ℝ => DLMF.Bessel.besselK (1 / 3) ((2 / 3 * u : ℝ) : ℂ)) (t ^ (3 / 2 : ℝ))) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  rw [airyAi_eq_besselK ht, Real.sqrt_div' t (by norm_num : (0:ℝ) ≤ 3)]
  have hs : ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow ht.le]; push_cast; rfl
  have e : (t : ℂ) ^ (α - 1) * (t : ℂ) ^ (1 / 2 : ℂ) = (t : ℂ) ^ ((α + 1 / 2) - 1) := by
    rw [← cpow_add _ _ ht0]; ring_nf
  simp only [smul_eq_mul, airyZeta]
  push_cast
  rw [hs, ← e]
  ring

/-- The Mellin transform of `Ai`: for `Re α > 0`,
`∫₀^∞ t^{α-1} Ai(t) dt = Γ(α)/(3^{(α+2)/3} Γ(α/3 + 2/3))` (DLMF 9.10.17). Proved from the Mellin
transform of `K_{1/3}` (DLMF 10.43.19), the substitution `ζ = (2/3) t^{3/2}` and Gauss's
multiplication formula for `m = 3`. -/
@[dlmf 9.10.E17]
theorem airyAi_mellin {α : ℂ} (hα : 0 < α.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (α - 1) * airyAi t) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (α - 1) * airyAi t) =
        Gamma α / ((3 : ℂ) ^ ((α + 2) / 3) * Gamma (α / 3 + 2 / 3)) := by
  set f : ℝ → ℂ := fun u => DLMF.Bessel.besselK (1 / 3) (u : ℂ) with hf
  set g : ℝ → ℂ := fun u => DLMF.Bessel.besselK (1 / 3) ((2 / 3 * u : ℝ) : ℂ) with hg
  set w : ℂ := (α + 1 / 2) / ((3 / 2 : ℝ) : ℂ) with hw
  have hwre : |(1 / 3 : ℂ).re| < w.re := by
    have : w.re = (2 * α.re + 1) / 3 := by
      rw [hw]; simp [div_re, Complex.normSq]; ring_nf
    rw [this]; norm_num; linarith
  have hconv : MellinConvergent (fun t : ℝ => g (t ^ (3 / 2 : ℝ))) (α + 1 / 2) := by
    rw [MellinConvergent.comp_rpow (by norm_num)]
    exact (MellinConvergent.comp_mul_left (f := f) (by norm_num)).mpr
      (DLMF.Bessel.besselK_mellinConvergent hwre)
  have hEq : EqOn (fun t : ℝ => (t : ℂ) ^ (α - 1) * airyAi t)
      (fun t : ℝ => ((π⁻¹ * (Real.sqrt 3)⁻¹ : ℝ) : ℂ) • ((t : ℂ) ^ ((α + 1 / 2) - 1) •
        g (t ^ (3 / 2 : ℝ)))) (Ioi 0) := fun t ht => airyMel_integrand ht
  refine ⟨IntegrableOn.congr_fun (Integrable.smul (((π⁻¹ * (Real.sqrt 3)⁻¹ : ℝ) : ℂ)) hconv)
    hEq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_smul]
  change ((π⁻¹ * (Real.sqrt 3)⁻¹ : ℝ) : ℂ) •
      mellin (fun t : ℝ => g (t ^ (3 / 2 : ℝ))) (α + 1 / 2) = _
  rw [mellin_comp_rpow, show g = fun t => f (2 / 3 * t) from rfl,
    mellin_comp_mul_left f _ (a := 2 / 3) (by norm_num), ← hw, DLMF.Bessel.mellin_besselK hwre]
  have hw' : w = (2 * α + 1) / 3 := by rw [hw]; push_cast; field_simp
  have hG := Complex.prod_Gamma_add_div (m := 3) (by norm_num) (α / 3)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero] at hG
  push_cast at hG
  norm_num at hG
  rw [show 3 * (α / 3) = α by ring, show (1 : ℂ) / 2 - α = 1 / 2 - α from rfl] at hG
  have g1 : (w - 1 / 3) / 2 = α / 3 := by rw [hw']; ring
  have g2 : (w + 1 / 3) / 2 = α / 3 + 1 / 3 := by rw [hw']; ring
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have h3 : (3 : ℂ) ≠ 0 := three_ne_zero
  have c1 : (((2 / 3 : ℝ)) : ℂ) ^ (-w) = (2 : ℂ) ^ (-w) * (3 : ℂ) ^ w := by
    rw [show ((2 / 3 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) / ((3 : ℝ) : ℂ) by push_cast; ring,
      div_cpow_ofReal_nonneg (by norm_num) (by norm_num), cpow_neg, cpow_neg]
    push_cast; field_simp; rw [← cpow_add _ _ h2]; simp
  have c2 : (2 : ℂ) ^ (-w) * 2 ^ (w - 2) = 1 / 4 := by
    rw [← cpow_add _ _ h2, show -w + (w - 2) = -(2 : ℕ) by push_cast; ring, cpow_neg,
      cpow_natCast]; norm_num
  have c3 : (3 : ℂ) ^ w * 3 ^ (1 / 2 - α) =
      3 * (3 : ℂ) ^ (1 / 2 : ℂ) * ((3 : ℂ) ^ ((α + 2) / 3))⁻¹ := by
    rw [← cpow_add _ _ h3, show w + (1 / 2 - α) = (1 : ℂ) + 1 / 2 + (-((α + 2) / 3)) by
      rw [hw']; ring, cpow_add _ _ h3, cpow_add _ _ h3, cpow_one, cpow_neg]
  have c4 : ((Real.sqrt 3 : ℝ) : ℂ) = (3 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]; push_cast; rfl
  have hs3 : (3 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by rw [← c4];
                                             exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hG3 : Gamma (α / 3 + 2 / 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [div_ofNat_re]; linarith)
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc3 : (3 : ℂ) ^ ((α + 2) / 3) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by
    intro h; have := congrArg Complex.re h; simp [div_ofNat_re] at this; linarith)).mpr h3
  rw [g1, g2, c1, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  simp only [smul_eq_mul, real_smul]
  push_cast
  rw [c4]
  have key : Gamma (α / 3) * Gamma (α / 3 + 1 / 3) =
      2 * π * 3 ^ (1 / 2 - α) * Gamma α / Gamma (α / 3 + 2 / 3) := by
    rw [eq_div_iff hG3, hG]
  rw [mul_assoc (2 ^ (w - 2)), key]
  have hA0 : (2 : ℂ) ^ (-w) ≠ 0 := by rw [cpow_def_of_ne_zero h2]; exact exp_ne_zero _
  have hC0 : (3 : ℂ) ^ w ≠ 0 := by rw [cpow_def_of_ne_zero h3]; exact exp_ne_zero _
  generalize (2 : ℂ) ^ (-w) = A at c2 hA0 ⊢
  generalize (2 : ℂ) ^ (w - 2) = B at c2 ⊢
  generalize (3 : ℂ) ^ w = C at c3 hC0 ⊢
  generalize (3 : ℂ) ^ (1 / 2 - α) = D at c3 ⊢
  generalize (3 : ℂ) ^ (1 / 2 : ℂ) = S at c3 hs3 ⊢
  generalize (3 : ℂ) ^ ((α + 2) / 3) = X at c3 hc3 ⊢
  generalize Gamma (α / 3 + 2 / 3) = Gm at hG3 ⊢
  have hB : B = 1 / (4 * A) := by field_simp; linear_combination 4 * c2
  have hD : D = 3 * S / (X * C) := by
    rw [eq_div_iff (mul_ne_zero hc3 hC0)]
    field_simp at c3
    linear_combination c3
  subst hB hD
  field_simp
  ring

/-- For `z ≠ 0`, `|ph z| < 2π/3`:
`Ai(z) = (3 z^{5/4} e^{-ζ}/(4π)) ∫₀^∞ t^{-3/4} e^{-(2/3)t^{3/2}} Ai(t)/(z^{3/2} + t^{3/2}) dt` (DLMF
9.10.18). -/
@[dlmf 9.10.E18]
theorem airyAi_stieltjes {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 2 * π / 3) :
    airyAi z = 3 * z ^ (5 / 4 : ℂ) * exp (-airyZetaComplex z) / (4 * π) *
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-3 / 4 : ℂ) * exp (-(airyZeta t : ℂ)) *
        airyAi t / (z ^ (3 / 2 : ℂ) + (t : ℂ) ^ (3 / 2 : ℂ)) := by
  rw [StieltjesRepresentation.airyAi_eq_tricomi hz0 hz,
    StieltjesRepresentation.kummerU_eq_stieltjes hz0 hz]
  have hi := StieltjesRepresentation.integral_kernel_transform z
  have hp := StieltjesRepresentation.cpow_normalization hz0 hz
  unfold StieltjesRepresentation.airyKernel at hi
  calc _ = exp (-airyZetaComplex z) * (2 * airyZetaComplex z) ^ (5 / 6 : ℂ) /
      (2 * π) * (StieltjesRepresentation.normalization * ∫ t : ℝ in Ioi 0,
        StieltjesRepresentation.tricomiKernel (2 * airyZetaComplex z) t) := by ring
    _ = (3 * exp (-airyZetaComplex z) / (4 * π)) *
        ((2 * airyZetaComplex z) ^ (5 / 6 : ℂ) * (4 / 3 : ℂ) ^ (-5 / 6 : ℂ)) *
          ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-3 / 4 : ℂ) * exp (-(airyZeta t : ℂ)) *
            airyAi t / (z ^ (3 / 2 : ℂ) + (t : ℂ) ^ (3 / 2 : ℂ)) := by rw [hi]; ring
    _ = _ := by rw [hp]; ring

/-- For a solution `w` of Airy's equation on the real line,
`∫₀ˣ ∫₀ᵛ w = x ∫₀ˣ w - w'(x) + w'(0)`. -/
theorem IsAirySolution.integral_integral_eq {w w' : ℂ → ℂ} (hw : IsAirySolution w w') (x : ℝ) :
    (∫ v : ℝ in 0..x, ∫ t : ℝ in 0..v, w t) =
      (x : ℂ) * (∫ t : ℝ in 0..x, w t) - w' x + w' 0 := by
  have hc : Continuous fun t : ℝ => w t :=
    (continuous_iff_continuousAt.mpr fun z => (hw z).1.continuousAt).comp continuous_ofReal
  have hP : ∀ v : ℝ, HasDerivAt (fun v : ℝ => ∫ t : ℝ in 0..v, w t) (w v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hPc : Continuous fun v : ℝ => ∫ t : ℝ in 0..v, w t :=
    continuous_iff_continuousAt.mpr fun v => (hP v).continuousAt
  have hH : ∀ v : ℝ, HasDerivAt (fun v : ℝ => (v : ℂ) * (∫ t : ℝ in 0..v, w t) - w' v)
      (∫ t : ℝ in 0..v, w t) v := by
    intro v
    have h1 := (hasDerivAt_id (v : ℂ)).comp_ofReal.mul (hP v)
    have h2 := (hw v).2.comp_ofReal
    exact (h1.sub h2).congr_deriv (by simp)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun v _ => hH v) (hPc.intervalIntegrable _ _)
  rw [h]
  simp

/-- `∫₀^x ∫₀^v Ai(t) dt dv = x ∫₀^x Ai - Ai'(x) + Ai'(0)` (DLMF 9.10.20). -/
@[dlmf 9.10.E20]
theorem airyAi_double_integral (x : ℝ) :
    (∫ v : ℝ in 0..x, ∫ t : ℝ in 0..v, airyAi t) =
      (x : ℂ) * (∫ t : ℝ in 0..x, airyAi t) - airyAiDeriv x + airyAiDeriv 0 := by
  exact IsAirySolution.integral_integral_eq isAirySolution_airyAi x

/-- `∫₀^x ∫₀^v Bi(t) dt dv = x ∫₀^x Bi - Bi'(x) + Bi'(0)` (DLMF 9.10.21). -/
@[dlmf 9.10.E21]
theorem airyBi_double_integral (x : ℝ) :
    (∫ v : ℝ in 0..x, ∫ t : ℝ in 0..v, airyBi t) =
      (x : ℂ) * (∫ t : ℝ in 0..x, airyBi t) - airyBiDeriv x + airyBiDeriv 0 := by
  exact IsAirySolution.integral_integral_eq isAirySolution_airyBi x

/-- Repeated upper ordinary improper integrals, including the unintegrated base function. -/
@[expose]
def airyRepeatedTail : ℕ → ℝ → ℂ
  | 0 => fun t => airyAi (-t)
  | n + 1 => fun t => improperAtTop (airyRepeatedTail n) t

open AiryTail in
/-- The analytic construction agrees with the recursive improper-integral definition. -/
private lemma AiryTail.value_eq_airyRepeatedTail (n : ℕ) : value n = airyRepeatedTail n := by
  induction n with
  | zero => exact value_zero
  | succ n ih =>
      funext x
      have h := hasIntegralAtTop_value n x
      rw [ih] at h
      exact h.limUnder_eq.symm

open AiryTail in
/-- At the origin the normalized horizontal moment is evaluated by the Airy Mellin transform. -/
private lemma AiryTail.div_factorial_moment_zero (n : ℕ) :
    moment n 0 / (n.factorial : ℂ) =
      ((3 : ℂ) ^ (((n : ℂ) + 3) / 3) * Gamma (((n : ℂ) + 1) / 3 + 2 / 3))⁻¹ := by
  have hα : 0 < ((n : ℂ) + 1).re := by simp; positivity
  have h := (airyAi_mellin hα).2
  simp only [add_sub_cancel_right, cpow_natCast, Complex.Gamma_nat_eq_factorial] at h
  simp only [moment, zero_add]
  rw [h]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [div_div, mul_comm _ (n.factorial : ℂ), ← div_div, div_self hfac, one_div]
  congr 3
  ring

/-- Each recursive Airy tail converges as an ordinary improper integral, and its integral
is the next recursive tail. -/
theorem hasIntegralAtTop_airyRepeatedTail (n : ℕ) (x : ℝ) :
    HasIntegralAtTop (airyRepeatedTail n) x (airyRepeatedTail (n + 1) x) := by
  rw [← AiryTail.value_eq_airyRepeatedTail n, ← AiryTail.value_eq_airyRepeatedTail (n + 1)]
  exact AiryTail.hasIntegralAtTop_value n x

/-- Each positive-index recursive tail decays with exponent `-n/2 - 1/4`. -/
theorem isBigO_airyRepeatedTail {n : ℕ} (hn : 1 ≤ n) :
    airyRepeatedTail n =O[atTop] (fun x : ℝ => x ^ (-(n : ℝ) / 2 - 1 / 4)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← AiryTail.value_eq_airyRepeatedTail]
  refine (AiryTail.isBigO_value_succ k).congr (fun _ => rfl) (fun x => ?_)
  congr 1
  push_cast
  ring

open AiryTail in
/-- For `n ≥ 1`, the `n`-fold repeated integral of `Ai(-t)` from `0` to `∞` equals
`2 cos((n-1)π/3)/(3^{(n+2)/3} Γ(n/3 + 2/3))` (DLMF 9.10.22). -/
@[dlmf 9.10.E22]
theorem airyAi_repeated_integrals {n : ℕ} (hn : 1 ≤ n) :
    HasIntegralAtTop (airyRepeatedTail (n - 1)) 0
      (2 * cos (((n : ℂ) - 1) * π / 3) /
        ((3 : ℂ) ^ (((n : ℂ) + 2) / 3) * Gamma ((n : ℂ) / 3 + 2 / 3))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, ← value_eq_airyRepeatedTail]
  convert hasIntegralAtTop_value k 0 using 1
  simp only [value, rayTail, Complex.ofReal_zero, mul_zero, Nat.cast_succ, add_sub_cancel_right]
  have hEq :
      ((phase 1)⁻¹)^k / (k.factorial : ℂ) * moment k 0 +
          ((phase (-1))⁻¹)^k / (k.factorial : ℂ) * moment k 0 =
        (((phase 1)⁻¹)^k + ((phase (-1))⁻¹)^k) * (moment k 0 / (k.factorial : ℂ)) := by ring
  rw [hEq, phase_inv_pow_add, div_factorial_moment_zero]
  simp only [div_eq_mul_inv]
  congr 4
  ring

/-- `(t:ℂ)^(3/2)` is the real power for `t ≥ 0`. -/
theorem PrincipalValue.cpow_three_halves {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) ^ (3 / 2 : ℂ) = ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow ht]; push_cast; ring_nf

/-- `t ↦ t^{3/2}` is injective on `[0, ∞)`. -/
theorem PrincipalValue.cpow_ne {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (htx : t ≠ x) :
    (t : ℂ) ^ (3 / 2 : ℂ) - (x : ℂ) ^ (3 / 2 : ℂ) ≠ 0 := by
  rw [PrincipalValue.cpow_three_halves ht, PrincipalValue.cpow_three_halves hx,
      ← Complex.ofReal_sub,
    Complex.ofReal_ne_zero, sub_ne_zero]
  rcases lt_or_gt_of_ne htx with h | h
  · exact (Real.rpow_lt_rpow ht h (by norm_num)).ne
  · exact (Real.rpow_lt_rpow hx h (by norm_num)).ne'

/-- The disc `|s - x| < x` around `x > 0` lies in the slit plane. -/
private lemma PrincipalValue.ball_slitPlane {x : ℝ} :
    ∀ s ∈ Metric.ball (x : ℂ) x, s ∈ slitPlane := by
  intro s hs
  refine mem_slitPlane_iff.mpr (Or.inl ?_)
  have h1 := abs_re_le_norm (s - x)
  rw [Metric.mem_ball, dist_eq_norm] at hs
  simp only [sub_re, ofReal_re] at h1
  linarith [neg_abs_le (s.re - x)]

/-- The difference quotient `D = dslope (s ↦ s^{3/2}) x`, `x > 0`, is differentiable at `x`,
nonzero and continuous at every `t ≥ 0`. -/
private lemma PrincipalValue.dslope_facts {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℂ (dslope (fun s : ℂ => s ^ (3 / 2 : ℂ)) x) x ∧
      dslope (fun s : ℂ => s ^ (3 / 2 : ℂ)) x x ≠ 0 ∧
      (∀ t : ℝ, 0 ≤ t → dslope (fun s : ℂ => s ^ (3 / 2 : ℂ)) x t ≠ 0) ∧
      ∀ t : ℝ, 0 ≤ t → ContinuousAt (dslope (fun s : ℂ => s ^ (3 / 2 : ℂ)) x) t := by
  set φ : ℂ → ℂ := fun s => s ^ (3 / 2 : ℂ) with hφ
  set D : ℂ → ℂ := dslope φ x with hD
  have hslit := PrincipalValue.ball_slitPlane (x := x)
  have hball : Metric.ball (x : ℂ) x ∈ 𝓝 (x : ℂ) := Metric.ball_mem_nhds _ hx
  have hφd : DifferentiableOn ℂ φ (Metric.ball (x : ℂ) x) := fun s hs =>
    (Complex.hasStrictDerivAt_cpow_const (c := (3/2 : ℂ)) (hslit s hs)).hasDerivAt
      |>.differentiableAt.differentiableWithinAt
  have hDd : DifferentiableAt ℂ D x :=
    ((differentiableOn_dslope hball).mpr hφd).differentiableAt hball
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hDx : D x ≠ 0 := by
    have hxs : (x : ℂ) ∈ slitPlane := hslit _ (Metric.mem_ball_self hx)
    rw [hD, dslope_same,
        (Complex.hasStrictDerivAt_cpow_const (c := (3/2 : ℂ)) hxs).hasDerivAt.deriv]
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, cpow_eq_zero_iff]; tauto
  have hDne : ∀ t : ℝ, 0 ≤ t → D t ≠ 0 := by
    intro t ht
    by_cases htx : t = x
    · rw [htx]; exact hDx
    have htx' : (t : ℂ) ≠ x := by exact_mod_cast htx
    simp only [hD, dslope_of_ne _ htx', slope_def_module, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr htx')) (PrincipalValue.cpow_ne ht hx.le htx)
  have hDc : ∀ t : ℝ, 0 ≤ t → ContinuousAt D t := by
    intro t ht
    by_cases htx : t = x
    · rw [htx]; exact hDd.continuousAt
    have htx' : (t : ℂ) ≠ x := by exact_mod_cast htx
    have hφc : ContinuousAt φ t :=
      continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using ht)) (by norm_num)
    have hsl : ContinuousAt (fun s : ℂ => (s - x)⁻¹ * (φ s - φ x)) t :=
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr htx')).mul
        (hφc.sub continuousAt_const)
    refine hsl.congr ?_
    filter_upwards [isOpen_ne.mem_nhds htx'] with s hs
    simp only [hD, dslope_of_ne _ hs, slope_def_module, smul_eq_mul]
  exact ⟨hDd, hDx, hDne, hDc⟩

/-- The integrand of the principal value in DLMF 9.10.19 is integrable on `(d, ∞)` for
`d > x > 0`: it is `O(t^{-3/2})` there. -/
lemma PrincipalValue.tail_integrableOn {x : ℝ} (hx : 0 < x) {d : ℝ} (hd : x < d) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-3 / 4 : ℂ) * exp (-(airyZeta t : ℂ)) *
      airyAi t / ((x : ℂ) ^ (3 / 2 : ℂ) - (t : ℂ) ^ (3 / 2 : ℂ))) (Ioi d) := by
  have hAc : Continuous fun t : ℝ => airyAi t := differentiable_airyAi.continuous.comp
    continuous_ofReal
  have hζc : Continuous airyZeta := by
    unfold airyZeta; exact continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hd0 : 0 < d := lt_trans hx hd
  obtain ⟨C, hC0, hC⟩ := LaplaceTransforms.pos_bound 0
  set ρ : ℝ := (x / d) ^ (3 / 2 : ℝ) with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by positivity) ((div_lt_one hd0).mpr hd) (by norm_num)
  set K : ℝ := d ^ (-3 / 4 : ℝ) * C / (1 - ρ)
  have hK : IntegrableOn (fun t : ℝ => K * t ^ (-3 / 2 : ℝ)) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hd0).const_mul K
  refine hK.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := lt_trans hd0 ht
    have htx : t ≠ x := ne_of_gt (lt_trans hd ht)
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div ?_ ?_ ?_)
    · refine ContinuousAt.mul (ContinuousAt.mul ?_
        (Complex.continuous_exp.comp (continuous_ofReal.comp hζc).neg).continuousAt)
        hAc.continuousAt
      exact continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne')
    · exact continuousAt_const.sub
        (continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne'))
    · intro h0; exact PrincipalValue.cpow_ne ht0.le hx.le htx (by linear_combination -h0)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    have ht0 : 0 < t := lt_trans hd0 ht
    have hdt : d ≤ t := le_of_lt ht
    have h32 : 0 < t ^ (3 / 2 : ℝ) := by positivity
    have hden : (1 - ρ) * t ^ (3 / 2 : ℝ) ≤ t ^ (3 / 2 : ℝ) - x ^ (3 / 2 : ℝ) := by
      have : x ^ (3 / 2 : ℝ) ≤ ρ * t ^ (3 / 2 : ℝ) := by
        rw [hρ, ← Real.mul_rpow (by positivity) ht0.le]
        refine Real.rpow_le_rpow hx.le ?_ (by norm_num)
        rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
        exact mul_le_mul_of_nonneg_left hdt hx.le
      linarith
    have hnd : ‖(x : ℂ) ^ (3 / 2 : ℂ) - (t : ℂ) ^ (3 / 2 : ℂ)‖ =
        t ^ (3 / 2 : ℝ) - x ^ (3 / 2 : ℝ) := by
      rw [PrincipalValue.cpow_three_halves hx.le,
          PrincipalValue.cpow_three_halves ht0.le, ← ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg]
      have := Real.rpow_le_rpow hx.le (lt_trans hd ht).le (by norm_num : (0:ℝ) ≤ 3/2)
      linarith
    have hn1 : ‖(t : ℂ) ^ (-3 / 4 : ℂ)‖ ≤ d ^ (-3 / 4 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have : ((-3 / 4 : ℂ)).re = (-3/4 : ℝ) := by norm_num
      rw [this]
      exact Real.rpow_le_rpow_of_nonpos hd0 hdt (by norm_num)
    have hn2 : ‖exp (-(airyZeta t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      simp only [neg_re, ofReal_re, Real.exp_le_one_iff, neg_nonpos]
      unfold airyZeta; positivity
    have hn3 : ‖airyAi t‖ ≤ C := by
      have := (hC t ht0.le).1; simpa using this
    have hnum : ‖(t : ℂ) ^ (-3 / 4 : ℂ) * exp (-(airyZeta t : ℂ)) * airyAi t‖ ≤
        d ^ (-3 / 4 : ℝ) * C := by
      rw [norm_mul, norm_mul]
      calc ‖(t : ℂ) ^ (-3 / 4 : ℂ)‖ * ‖exp (-(airyZeta t : ℂ))‖ * ‖airyAi t‖
          ≤ d ^ (-3 / 4 : ℝ) * 1 * C := by gcongr
        _ = _ := by ring
    rw [norm_div, hnd, show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg ht0.le,
      mul_comm K, ← div_eq_inv_mul]
    have h1ρ : 0 < 1 - ρ := by linarith
    calc _ ≤ d ^ (-3 / 4 : ℝ) * C / ((1 - ρ) * t ^ (3 / 2 : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = K / t ^ (3 / 2 : ℝ) := by simp only [K]; field_simp

/-- Convergence of the symmetric principal value in DLMF 9.10.19. -/
@[dlmf 9.10.E19]
theorem airyBi_stieltjes_principalValue_converges {x : ℝ} (hx : 0 < x) :
    let f := fun t : ℝ => (t : ℂ) ^ (-3 / 4 : ℂ) * exp (-(airyZeta t : ℂ)) *
      airyAi t / ((x : ℂ) ^ (3 / 2 : ℂ) - (t : ℂ) ^ (3 / 2 : ℂ))
    HasPrincipalValueIoi f x (principalValueIoi f x) := by
  intro f
  set φ : ℂ → ℂ := fun s => s ^ (3 / 2 : ℂ) with hφ
  set D : ℂ → ℂ := dslope φ x with hD
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (-3 / 4 : ℂ) * exp (-(airyZeta t : ℂ)) * airyAi t with hg
  set h : ℝ → ℂ := fun t => g t * (-(D t)⁻¹) with hh
  have hfh : ∀ t : ℝ, t ≠ x → f t = h t / (t - x) := by
    intro t htx
    have htx' : (t : ℂ) ≠ x := by exact_mod_cast htx
    have hDt : D t = ((t : ℂ) - x)⁻¹ * (φ t - φ x) := by
      simp only [hD, dslope_of_ne _ htx', slope_def_module, smul_eq_mul]
    have hsub : (t : ℂ) - x ≠ 0 := sub_ne_zero.mpr htx'
    simp only [f, h, hDt, hφ, hg]
    rw [mul_inv, inv_inv]
    by_cases hz : (t : ℂ) ^ (3 / 2 : ℂ) - (x : ℂ) ^ (3 / 2 : ℂ) = 0
    · rw [hz, show (x : ℂ) ^ (3 / 2 : ℂ) - (t : ℂ) ^ (3 / 2 : ℂ) = 0 by
        linear_combination -hz]
      simp
    · have hz' : (x : ℂ) ^ (3 / 2 : ℂ) - (t : ℂ) ^ (3 / 2 : ℂ) ≠ 0 := by
        intro h0; exact hz (by linear_combination -h0)
      field_simp
      ring
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hslit := PrincipalValue.ball_slitPlane (x := x)
  obtain ⟨hDd, hDx, hDne, hDc⟩ := PrincipalValue.dslope_facts hx
  have hζc : Continuous airyZeta := by
    unfold airyZeta; exact continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hAc : Continuous fun t : ℝ => airyAi t := differentiable_airyAi.continuous.comp
    continuous_ofReal
  set b : ℝ := 2 * x with hb
  have hxb : x < b := by rw [hb]; linarith
  have hgi : IntegrableOn g (Icc 0 b) := by
    have h1 := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := b)
      (r := (-3/4 : ℂ)) (by norm_num)
    have hec : Continuous fun t : ℝ => exp (-(airyZeta t : ℂ)) :=
      Complex.continuous_exp.comp (continuous_ofReal.comp hζc).neg
    have h2 := (h1.mul_continuousOn hec.continuousOn).mul_continuousOn hAc.continuousOn
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp h2
  have hqc : ContinuousOn (fun t : ℝ => -(D t)⁻¹) (Icc 0 b) := fun t ht =>
    (((hDc t ht.1).comp continuous_ofReal.continuousAt).inv₀ (hDne t ht.1)).neg.continuousWithinAt
  have hhi : IntegrableOn h (Icc 0 b) := hgi.mul_continuousOn hqc isCompact_Icc
  have hgd : DifferentiableAt ℝ g x := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) ^ (-3 / 4 : ℂ)) x :=
      ((hasDerivAt_id (x : ℂ)).cpow_const (c := (-3/4 : ℂ))
        (hslit _ (Metric.mem_ball_self hx))).comp_ofReal.differentiableAt
    have hζ : DifferentiableAt ℝ airyZeta x := by
      unfold airyZeta
      exact (differentiableAt_id.rpow_const (Or.inl hx.ne')).const_mul _
    have h2 : DifferentiableAt ℝ (fun t : ℝ => exp (-(airyZeta t : ℂ))) x :=
      (hζ.hasDerivAt.ofReal_comp.neg.cexp).differentiableAt
    have h3 : DifferentiableAt ℝ (fun t : ℝ => airyAi t) x :=
      (hasDerivAt_airyAi (x : ℂ)).comp_ofReal.differentiableAt
    exact (h1.mul h2).mul h3
  have hhd : DifferentiableAt ℝ h x := by
    have hq : DifferentiableAt ℝ (fun t : ℝ => -(D t)⁻¹) x :=
      ((hDd.inv hDx).neg).hasDerivAt.comp_ofReal.differentiableAt
    exact hgd.mul hq
  have hsub0 := pv_integrableOn_sub_of_differentiableAt hhi hhd
  have hsub : IntegrableOn (fun t => f t - h x / (t - x)) (Icc 0 b) := by
    refine hsub0.congr_fun_ae ?_
    have : ∀ᵐ t ∂(volume.restrict (Icc 0 b)), t ≠ x :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [this] with t ht
    simp only [hfh t ht]
  have htail : ∀ d : ℝ, x < d → IntegrableOn f (Ioi d) := fun d hd =>
    PrincipalValue.tail_integrableOn hx hd
  have hP := hasPrincipalValueIoi_of_integrableOn_sub (h x) hx hxb hsub htail
  rw [principalValueIoi, hP.2.2.2.limUnder_eq]
  exact hP

end DLMF.Airy

end
