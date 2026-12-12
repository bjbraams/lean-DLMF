/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.IntegralRepresentations.Exterior
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import DLMF.Legendre.Toroidal
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.Associated.BoundaryAndConnections
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Hypergeometric.ParameterHolomorphy
import ToMathlib.Analysis.SpecialFunctions.Pow
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Topology.Algebra.Module.Cardinality
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexValues

/-!
# Boundary values of associated Legendre functions

The boundary function, the continuation of the Ferrers functions into the unit disk, and the
boundary representatives of `P^μ_ν` and `𝑸^μ_ν` on the cut `(-1, 1)`.

## Main definitions

* `legendreBoundary`: a boundary value, with convergence asserted separately.
* `ferrersPCont`, `ferrersQCont`: `𝖯^μ_ν` and `𝖰^μ_ν` continued analytically off `(-1, 1)` into
  the unit disk.
* `olverQSide`, `olverQSideHyp`: the boundary representatives of `𝑸^μ_ν` continued into the
  disk, the latter the right side of DLMF 14.23.3.

## Main results

* `associatedP_boundary_upper`: DLMF 14.23.1 from above.
* `associatedP_eq_ferrersPCont`: `P^μ_ν` in the upper or lower half-plane through the continued
  Ferrers function.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat ComplexConjugate

namespace DLMF.Legendre

/-- Boundary value with convergence asserted separately. -/
@[expose]
def legendreBoundary (F : ℂ → ℂ) (s x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0:ℝ)) (fun ε : ℝ => F (x+s*I*ε))

/-- The defining equation of `legendreBoundary`. -/
theorem legendreBoundary_def (F : ℂ → ℂ) (s x : ℝ) :
    legendreBoundary F s x = limUnder (𝓝[>] (0:ℝ)) (fun ε : ℝ => F (x+s*I*ε)) := rfl

/-- Boundary values of `associatedP` from either side of the cut `(-1, 1)`. -/
lemma associatedP_boundary_value (ν μ : ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun ε : ℝ => associatedP ν μ (x+(s:ℂ)*I*ε)) (𝓝[>] (0:ℝ))
      (𝓝 (exp (-(s:ℂ)*μ*π*I/2)*ferrersP ν μ x)) := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have hz : Tendsto (fun ε : ℝ => (x:ℂ)+(s:ℂ)*I*ε) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)) := by
    have : Continuous (fun ε : ℝ => (x:ℂ)+(s:ℂ)*I*ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  -- the factor log (z - 1)
  have hlogm : Tendsto (fun ε : ℝ => log ((x:ℂ)+(s:ℂ)*I*ε - 1)) (𝓝[>] (0:ℝ))
      (𝓝 ((Real.log (1-x) : ℂ) + s*π*I)) := by
    have hre : ((x:ℂ) - 1).re < 0 := by simp; linarith [hx.2]
    have him : ((x:ℂ) - 1).im = 0 := by simp
    have hnorm : Real.log ‖(x:ℂ) - 1‖ = Real.log (1 - x) := by
      rw [show (x:ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
                                                  Real.norm_eq_abs,
        abs_of_neg (by linarith [hx.2])]; ring_nf
    have hw : Tendsto (fun ε : ℝ => (x:ℂ)+(s:ℂ)*I*ε - 1) (𝓝[>] (0:ℝ)) (𝓝 ((x:ℂ) - 1)) :=
      hz.sub_const 1
    rcases hs with rfl | rfl
    · have hw' : Tendsto (fun ε : ℝ => (x:ℂ)+((1:ℝ):ℂ)*I*ε - 1) (𝓝[>] (0:ℝ))
          (𝓝[{w : ℂ | 0 ≤ w.im}] ((x:ℂ) - 1)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hw, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ε hε
        show 0 ≤ ((x:ℂ)+((1:ℝ):ℂ)*I*ε - 1).im
        simp; exact le_of_lt hε
      have := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp hw'
      rw [hnorm] at this
      convert this using 2
      · rfl
      · push_cast; ring
    · have hw' : Tendsto (fun ε : ℝ => (x:ℂ)+((-1:ℝ):ℂ)*I*ε - 1) (𝓝[>] (0:ℝ))
          (𝓝[{w : ℂ | w.im < 0}] ((x:ℂ) - 1)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hw, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ε hε
        show ((x:ℂ)+((-1:ℝ):ℂ)*I*ε - 1).im < 0
        simp; exact hε
      have := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp hw'
      rw [hnorm] at this
      convert this using 2
      · rfl
      · push_cast; ring
  have hlogp : Tendsto (fun ε : ℝ => log ((x:ℂ)+(s:ℂ)*I*ε + 1)) (𝓝[>] (0:ℝ))
      (𝓝 ((Real.log (1+x) : ℂ))) := by
    have hsl : (x:ℂ) + 1 ∈ slitPlane := Or.inl (by simp; linarith)
    have := ((continuousAt_clog hsl).tendsto).comp (hz.add_const 1)
    rw [show (x:ℂ) + 1 = ((1 + x : ℝ) : ℂ) by push_cast; ring, ← ofReal_log h1.le] at this
    exact this
  have hF : Tendsto (fun ε : ℝ =>
      regularizedGaussHypergeometric (ν+1) (-ν) (1-μ) ((1-((x:ℂ)+(s:ℂ)*I*ε))/2))
      (𝓝[>] (0:ℝ)) (𝓝 (regularizedGaussHypergeometric (ν+1) (-ν) (1-μ) ((1-(x:ℂ))/2))) := by
    have hcut : (1-(x:ℂ))/2 ∈ cutPlane := by
      rw [mem_cutPlane, show (1:ℂ) - (1-(x:ℂ))/2 = (((1+x)/2 : ℝ) : ℂ) by push_cast; ring]
      exact Or.inl (by simp only [ofReal_re]; linarith)
    have hc := ((analyticOnNhd_regularizedGaussHypergeometric (ν+1) (-ν) (1-μ)) _ hcut).continuousAt
    exact hc.tendsto.comp ((hz.const_sub 1).div_const 2)
  have hE := ((continuous_exp.tendsto _).comp ((hlogp.sub hlogm).const_mul (μ/2)))
  have := hE.mul hF
  unfold associatedP
  convert this using 2
  · rfl
  rw [ferrersP, Complex.ofReal_cpow_eq_exp (div_pos h1 h2), Real.log_div h1.ne' h2.ne', ← mul_assoc,
    ← exp_add]
  congr 2; push_cast; ring

/-- DLMF 14.23.1 (upper side): for `-1 < x < 1`, `P^μ_ν(x + iε) → e^{-μπi/2} 𝖯^μ_ν(x)` as `ε →
0⁺`. -/
@[dlmf 14.23.E1]
theorem associatedP_boundary_upper (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun ε : ℝ => associatedP ν μ (x+(1:ℂ)*I*ε)) (𝓝[>] (0:ℝ))
        (𝓝 (exp (-(1:ℂ)*μ*π*I/2)*ferrersP ν μ x)) := by
  have h := associatedP_boundary_value ν μ 1 (Or.inl rfl) hx
  simpa only [ofReal_one] using h

/-- Two functions continuous at a point and agreeing near it off a countable set agree there. -/
theorem apply_eq_of_continuousAt_of_eventually_eq_off_countable {f g : ℂ → ℂ} {μ₀ : ℂ} (hf :
    ContinuousAt f μ₀)
    (hg : ContinuousAt g μ₀) {S : Set ℂ} (hS : S.Countable) (h : ∀ᶠ μ in 𝓝 μ₀, μ ∉ S → f μ = g μ) :
    f μ₀ = g μ₀ := by
  have : (𝓝[Sᶜ] μ₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp ((hS.dense_compl ℂ).closure_eq ▸ mem_univ _)
  have hev : f =ᶠ[𝓝[Sᶜ] μ₀] g := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with μ h1 h2 using h1 h2
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-- `𝖯^μ_ν` continued analytically off `(-1,1)` into the unit disk. -/
@[expose]
noncomputable def ferrersPCont (ν μ z : ℂ) : ℂ :=
  exp (μ/2*(log (1+z)-log (1-z)))*regularizedGaussHypergeometric (ν+1) (-ν) (1-μ) ((1-z)/2)

/-- The defining equation of `ferrersPCont`. -/
theorem ferrersPCont_def (ν μ z : ℂ) :
    ferrersPCont ν μ z =
      exp (μ/2*(log (1+z)-log (1-z)))*regularizedGaussHypergeometric (ν+1) (-ν) (1-μ) ((1-z)/2) :=
  rfl

/-- `𝖰^μ_ν` continued analytically off `(-1,1)` into the unit disk. -/
@[expose]
noncomputable def ferrersQCont (ν μ z : ℂ) : ℂ :=
  -π/2*sin ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+1)/2)/Gamma ((ν-μ+2)/2)*(1-z^2)^(-μ/2)*
    regularizedGaussHypergeometric (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) (z^2))+
  π/2*cos ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+2)/2)/Gamma ((ν-μ+1)/2)*z*(1-z^2)^(-μ/2)*
    regularizedGaussHypergeometric ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2) (z^2))

/-- The defining equation of `ferrersQCont`. -/
theorem ferrersQCont_def (ν μ z : ℂ) :
    ferrersQCont ν μ z =
      -π/2*sin ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+1)/2)/Gamma ((ν-μ+2)/2)*(1-z^2)^(-μ/2)*
        regularizedGaussHypergeometric (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) (z^2))+
      π/2*cos ((ν+μ)*π/2)*(2^μ*Gamma ((ν+μ+2)/2)/Gamma ((ν-μ+1)/2)*z*(1-z^2)^(-μ/2)*
        regularizedGaussHypergeometric ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2) (z^2)) := rfl

/-- On real arguments, the disk continuation `ferrersQCont ν μ` agrees with the Ferrers function
`𝖰^μ_ν = ferrersQ ν μ` (by definition). -/
theorem ferrersQCont_ofReal (ν μ : ℂ) (x : ℝ) : ferrersQCont ν μ x = ferrersQ ν μ x := rfl

/-- For `-1 < x < 1`, the disk continuation `ferrersPCont ν μ x` equals the Ferrers function
`𝖯^μ_ν(x)`. -/
theorem ferrersPCont_ofReal (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersPCont ν μ x = ferrersP ν μ x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  rw [ferrersPCont, ferrersP, Complex.ofReal_cpow_eq_exp (div_pos h1 h2),
      Real.log_div h1.ne' h2.ne',
    show (1:ℂ)+x = ((1+x:ℝ):ℂ) by push_cast; ring, show (1:ℂ)-x = ((1-x:ℝ):ℂ) by push_cast; ring,
    ← ofReal_log h1.le, ← ofReal_log h2.le]
  push_cast; ring_nf

/-- For `|z| < 1`, the points `1 + z`, `1 - z` and `1 - z²` lie in the slit plane and `(1 - z)/2`
and `z²` lie in the cut plane `ℂ \ [1, ∞)`. -/
theorem mem_slitPlane_and_cutPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) :
    1+z ∈ slitPlane ∧ 1-z ∈ slitPlane ∧ (1-z)/2 ∈ cutPlane ∧ 1-z^2 ∈ slitPlane ∧
        z^2 ∈ cutPlane := by
  have hn : ‖z‖ < 1 := by simpa using hz
  have hre := abs_re_le_norm z
  have hre' : |z.re| < 1 := lt_of_le_of_lt hre hn
  have hsq : ‖z^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hre2 : |(z^2).re| < 1 := lt_of_le_of_lt (abs_re_le_norm _) hsq
  refine ⟨Or.inl ?_, Or.inl ?_, ?_, Or.inl ?_, mem_cutPlane_of_norm_lt_one hsq⟩
  · simp; linarith [(abs_lt.mp hre').1]
  · simp; linarith [(abs_lt.mp hre').2]
  · rw [mem_cutPlane, show (1:ℂ)-(1-z)/2 = (1+z)/2 by ring]
    exact Or.inl (by simp; linarith [(abs_lt.mp hre').1])
  · have : (1-z^2).re = 1-(z^2).re := by simp
    rw [this]; linarith [(abs_lt.mp hre2).2]

/-- `ferrersPCont ν μ` is analytic on the open unit disk. -/
theorem ferrersPCont_analytic (ν μ : ℂ) : AnalyticOnNhd ℂ (ferrersPCont ν μ)
    (Metric.ball (0:ℂ) 1) := by
  intro z hz
  obtain ⟨hp, hm, hc, -, -⟩ := mem_slitPlane_and_cutPlane_of_mem_ball hz
  have hG : AnalyticAt ℂ
      (fun w : ℂ => regularizedGaussHypergeometric (ν+1) (-ν) (1-μ) ((1-w)/2)) z :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ hc).comp_of_eq (by fun_prop) rfl
  have hE : AnalyticAt ℂ (fun w : ℂ => exp (μ/2*(log (1+w)-log (1-w)))) z := by
    fun_prop (disch := assumption)
  exact hE.mul hG

/-- `ferrersQCont ν μ` is analytic on the open unit disk. -/
theorem ferrersQCont_analytic (ν μ : ℂ) : AnalyticOnNhd ℂ (ferrersQCont ν μ)
    (Metric.ball (0:ℂ) 1) := by
  intro z hz
  obtain ⟨-, -, -, hs, hc⟩ := mem_slitPlane_and_cutPlane_of_mem_ball hz
  have hW : AnalyticAt ℂ (fun w : ℂ => (1-w^2)^(-μ/2)) z :=
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ => 1-w^2) z).cpow analyticAt_const hs
  have hG1 : AnalyticAt ℂ
      (fun w : ℂ => regularizedGaussHypergeometric (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) (w^2)) z :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ hc).comp_of_eq (by fun_prop) rfl
  have hG2 : AnalyticAt ℂ
      (fun w : ℂ => regularizedGaussHypergeometric ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2) (w^2)) z :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ hc).comp_of_eq (by fun_prop) rfl
  unfold ferrersQCont
  exact (analyticAt_const.mul (analyticAt_const.mul hW |>.mul hG1)).add
    (analyticAt_const.mul (((analyticAt_const.mul analyticAt_id).mul hW).mul hG2))

/-- If `ν + μ₀` is not a negative integer and `|z| < 1`, then `μ ↦ ferrersQCont ν μ z` is continuous
at `μ₀`. -/
theorem continuousAt_ferrersQCont_order {ν μ₀ : ℂ} (h : LegendreQRegular ν μ₀) {z : ℂ}
    (hz : z ∈ Metric.ball (0:ℂ) 1) : ContinuousAt (fun μ => ferrersQCont ν μ z) μ₀ := by
  obtain ⟨-, -, -, hsl, hc⟩ := mem_slitPlane_and_cutPlane_of_mem_ball hz
  have h1 : ∀ m : ℕ, (ν+μ₀+1)/2 ≠ -m := fun m hm => h (2*m) (by push_cast; linear_combination 2*hm)
  have h2 : ∀ m : ℕ, (ν+μ₀+2)/2 ≠ -m := fun m hm =>
      h (2*m+1) (by push_cast; linear_combination 2*hm)
  have c1 : ContinuousAt (fun μ => Gamma ((ν+μ+1)/2)) μ₀ :=
    ContinuousAt.comp (g := Gamma) (differentiableAt_Gamma _ h1).continuousAt (by fun_prop)
  have c2 : ContinuousAt (fun μ => Gamma ((ν+μ+2)/2)) μ₀ :=
    ContinuousAt.comp (g := Gamma) (differentiableAt_Gamma _ h2).continuousAt (by fun_prop)
  have r1 := (continuous_recip_Gamma.comp
      (by fun_prop : Continuous fun μ : ℂ => (ν-μ+2)/2)).continuousAt (x := μ₀)
  have r2 := (continuous_recip_Gamma.comp
      (by fun_prop : Continuous fun μ : ℂ => (ν-μ+1)/2)).continuousAt (x := μ₀)
  have hne := slitPlane_ne_zero hsl
  have p2 : Continuous fun μ : ℂ => (2:ℂ)^μ := continuous_const_cpow' (by norm_num)
  have pw : Continuous fun μ : ℂ => (1-z^2)^(-μ/2) :=
      (continuous_const_cpow' hne).comp (by fun_prop)
  have g1 := (differentiable_regularizedGaussHypergeometric_comp (A := fun μ : ℂ => -(ν+μ)/2)
      (B := fun μ : ℂ => (ν-μ+1)/2)
    (C := fun _ : ℂ => 1/2) (by fun_prop) (by fun_prop) (by fun_prop) hc).continuous
  have g2 := (differentiable_regularizedGaussHypergeometric_comp (A := fun μ : ℂ => (1-ν-μ)/2)
      (B := fun μ : ℂ => (ν-μ+2)/2)
    (C := fun _ : ℂ => 3/2) (by fun_prop) (by fun_prop) (by fun_prop) hc).continuous
  have hs : Continuous fun μ : ℂ => sin ((ν+μ)*π/2) := by fun_prop
  have hcs : Continuous fun μ : ℂ => cos ((ν+μ)*π/2) := by fun_prop
  unfold ferrersQCont
  exact ((continuousAt_const.mul hs.continuousAt).mul ((((p2.continuousAt.mul c1).mul r1).mul
    pw.continuousAt).mul g1.continuousAt)).add ((continuousAt_const.mul hcs.continuousAt).mul
    (((((p2.continuousAt.mul c2).mul r2).mul continuousAt_const).mul pw.continuousAt).mul
        g2.continuousAt))

/-- For `|z| < 1`, `μ ↦ ferrersPCont ν μ z` is continuous. -/
theorem continuous_ferrersPCont_order (ν : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) :
    Continuous fun μ => ferrersPCont ν μ z := by
  obtain ⟨-, -, hc, -, -⟩ := mem_slitPlane_and_cutPlane_of_mem_ball hz
  unfold ferrersPCont
  exact (by fun_prop : Continuous fun μ : ℂ => exp (μ/2*(log (1+z)-log (1-z)))).mul
    (differentiable_regularizedGaussHypergeometric_comp (A := fun _ : ℂ => ν+1)
        (B := fun _ : ℂ => -ν)
      (C := fun μ : ℂ => 1-μ) (by fun_prop) (by fun_prop) (by fun_prop) hc).continuous

/-- On the side `s Im z > 0`, `log (z-1) = log (1-z) + sπi`. -/
theorem log_sub_one_eq_log_one_sub_add_mul_pi_I {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ} (hz : 0 <
    s*z.im) :
    log (z-1) = log (1-z)+s*π*I := by
  have harg : arg (z-1) = arg (1-z)+s*π := by
    rw [show z-1 = -(1-z) by ring]
    rcases hs with rfl | rfl
    · exact (arg_neg_eq_arg_add_pi_of_im_neg (by simp; linarith)).trans (by ring)
    · rw [arg_neg_eq_arg_sub_pi_of_im_pos (by simp; linarith)]; ring
  apply Complex.ext
  · simp [log_re, norm_sub_rev]
  · simp [log_im, harg]

/-- For `s = ±1` and `s · Im z > 0`, `P^μ_ν(z) = e^{-sμπi/2} ferrersPCont ν μ z`, relating the
Legendre function to the continued Ferrers function in the upper or lower half-plane. -/
theorem associatedP_eq_ferrersPCont {s : ℝ} (hs : s = 1 ∨ s = -1) (ν μ : ℂ) {z : ℂ}
    (hz : 0 < s*z.im) :
    associatedP ν μ z = exp (-(s:ℂ)*μ*π*I/2)*ferrersPCont ν μ z := by
  unfold associatedP ferrersPCont
  rw [log_sub_one_eq_log_one_sub_add_mul_pi_I hs hz, ← mul_assoc, ← exp_add, add_comm z 1]
  congr 2; ring

/-- The boundary representative: `e^{sμπi/2}/Γ(ν+μ+1) (𝖰 - sπi/2 𝖯)` continued into the disk. -/
@[expose]
noncomputable def olverQSide (s : ℝ) (ν μ z : ℂ) : ℂ :=
  exp ((s:ℂ)*μ*π*I/2)/Gamma (ν+μ+1)*(ferrersQCont ν μ z-(s:ℂ)*π*I/2*ferrersPCont ν μ z)

/-- The defining equation of `olverQSide`. -/
theorem olverQSide_def (s : ℝ) (ν μ z : ℂ) :
    olverQSide s ν μ z =
      exp ((s:ℂ)*μ*π*I/2)/Gamma (ν+μ+1)*(ferrersQCont ν μ z-(s:ℂ)*π*I/2*ferrersPCont ν μ z) := rfl

/-- For `s = ±1`, `e^{sμπi/2} (cos(μπ) - s i sin(μπ)) = e^{-sμπi/2}`. -/
theorem exp_mul_cos_mul_pi_sub_mul_I_mul_sin_mul_pi {s : ℝ} (hs : s = 1 ∨ s = -1) (μ : ℂ) :
    exp ((s:ℂ)*μ*π*I/2)*(cos (μ*π)-(s:ℂ)*I*sin (μ*π)) = exp (-(s:ℂ)*μ*π*I/2) := by
  have hc : cos (μ*π)-(s:ℂ)*I*sin (μ*π) = exp (-(s:ℂ)*μ*π*I) := by
    rcases hs with rfl | rfl
    · rw [show -((1:ℝ):ℂ)*μ*π*I = (-(μ*π))*I by push_cast; ring, exp_mul_I, cos_neg, sin_neg]
      push_cast; ring
    · rw [show -((-1:ℝ):ℂ)*μ*π*I = (μ*π)*I by push_cast; ring, exp_mul_I]
      push_cast; ring
  rw [hc, ← exp_add]; congr 1; ring

/-- For `s = ±1`, `ν + μ` not a negative integer, `μ` not an integer and `|z| < 1`, `olverQSide s ν
μ z = π/(2 sin(μπ)) (e^{-sμπi/2} 𝖯^μ_ν(z)/Γ(ν+μ+1) - e^{sμπi/2} 𝖯^{-μ}_ν(z)/Γ(ν-μ+1))` with
continued Ferrers functions. -/
theorem olverQSide_eq_nonint {s : ℝ} (hs : s = 1 ∨ s = -1) {ν μ : ℂ} (h : LegendreQRegular ν μ)
    (hμ : ∀ n : ℤ, μ ≠ n) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) :
    olverQSide s ν μ z = π/(2*sin (μ*π))*(exp (-(s:ℂ)*μ*π*I/2)*ferrersPCont ν μ z*(Gamma (ν+μ+1))⁻¹-
      exp ((s:ℂ)*μ*π*I/2)*ferrersPCont ν (-μ) z*(Gamma (ν-μ+1))⁻¹) := by
  have hR : AnalyticOnNhd ℂ (olverQSide s ν μ) (Metric.ball (0:ℂ) 1) := fun w hw =>
    analyticAt_const.mul ((ferrersQCont_analytic ν μ w hw).sub
      (analyticAt_const.mul (ferrersPCont_analytic ν μ w hw)))
  have hG : AnalyticOnNhd ℂ (fun w => π/(2*sin (μ*π))*(exp (-(s:ℂ)*μ*π*I/2)*ferrersPCont ν μ w*
      (Gamma (ν+μ+1))⁻¹-exp ((s:ℂ)*μ*π*I/2)*ferrersPCont ν (-μ) w*(Gamma (ν-μ+1))⁻¹))
      (Metric.ball (0:ℂ) 1) := fun w hw =>
    analyticAt_const.mul
        (((analyticAt_const.mul (ferrersPCont_analytic ν μ w hw)).mul analyticAt_const).sub
      ((analyticAt_const.mul (ferrersPCont_analytic ν (-μ) w hw)).mul analyticAt_const))
  have h0 : ((0:ℝ):ℂ) ∈ Metric.ball (0:ℂ) 1 := by simp
  refine hR.eqOn_of_preconnected_of_frequently_eq hG (convex_ball _ _).isPreconnected h0 ?_ hz
  have ht := Complex.tendsto_ofReal_nhdsNE 0
  apply ht.frequently
  have hI : Ioo (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  refine Filter.Eventually.frequently (nhdsWithin_le_nhds (Filter.mem_of_superset hI ?_))
  intro y hy
  have hQ := ferrersQ_hypergeometric h hμ hy
  have hG1 : Gamma (ν+μ+1) ≠ 0 := Gamma_ne_zero (fun n he => h n (by linear_combination he))
  have hsn := Complex.sin_mul_pi_ne_zero hμ
  have hsn' : sin (π*μ) ≠ 0 := by rwa [mul_comm]
  have hc := exp_mul_cos_mul_pi_sub_mul_I_mul_sin_mul_pi hs μ
  show olverQSide s ν μ y = _
  unfold olverQSide
  rw [ferrersQCont_ofReal, ferrersPCont_ofReal ν μ hy, ferrersPCont_ofReal ν (-μ) hy, hQ, ← hc]
  field_simp
  ring

/-- For `s = ±1`, `ν + μ` not a negative integer, `|z| < 1` and `s · Im z > 0`, `𝑸^μ_ν(z) =
olverQSide s ν μ z`. -/
theorem olverQ_eq_olverQSide {s : ℝ} (hs : s = 1 ∨ s = -1) {ν μ : ℂ} (h : LegendreQRegular ν μ)
    {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) (him : 0 < s*z.im) :
    olverQ ν μ z = olverQSide s ν μ z := by
  have hz1 : z-1 ∈ slitPlane := Or.inr (by
    intro h0; simp at h0; rw [h0] at him; simp at him)
  have hreg : ∀ᶠ μ' in 𝓝 μ, LegendreQRegular ν μ' := by
    have hc : Continuous fun m : ℂ => ν+m+1 := by fun_prop
    have h' : ν+μ+1 ∈ {s : ℂ | ∀ m : ℕ, s ≠ -(m : ℂ)} := fun m hm => h m (by linear_combination hm)
    filter_upwards [(isOpen_not_neg_nat.preimage hc).mem_nhds h'] with μ' hμ' n hn
    exact hμ' n (by linear_combination hn)
  have hcR : ContinuousAt (fun μ => olverQSide s ν μ z) μ := by
    have hG1 : Gamma (ν+μ+1) ≠ 0 := Gamma_ne_zero (fun n he => h n (by linear_combination he))
    have cG : ContinuousAt (fun μ => Gamma (ν+μ+1)) μ :=
      ContinuousAt.comp (g := Gamma) (differentiableAt_Gamma _
        (fun m hm => h m (by linear_combination hm))).continuousAt (by fun_prop)
    unfold olverQSide
    exact (((by fun_prop : Continuous fun μ : ℂ =>
                  exp ((s:ℂ)*μ*π*I/2)).continuousAt).div cG hG1).mul
      ((continuousAt_ferrersQCont_order h hz).sub
        (continuousAt_const.mul (continuous_ferrersPCont_order ν hz).continuousAt))
  refine apply_eq_of_continuousAt_of_eventually_eq_off_countable (f := fun μ => olverQ ν μ z)
    (g := fun μ => olverQSide s ν μ z) (differentiable_olverQ_order ν z hz1).continuous.continuousAt
        hcR
    (countable_range (Int.cast : ℤ → ℂ)) ?_
  filter_upwards [hreg] with μ' hμ' hnS
  have hnint : ∀ n : ℤ, μ' ≠ n := fun n hn => hnS ⟨n, hn.symm⟩
  show olverQ ν μ' z = olverQSide s ν μ' z
  rw [olverQSide_eq_nonint hs hμ' hnint hz, olverQ_eq_nonint ν μ' hnint hz1,
    associatedP_eq_ferrersPCont hs ν μ' him, associatedP_eq_ferrersPCont hs ν (-μ') him]
  ring_nf

/-- Boundary values of `𝑸^μ_ν` from either side of the cut (DLMF 14.23.2). -/
theorem olverQ_boundary_value (ν μ : ℂ) (hr : LegendreQRegular ν μ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun ε : ℝ => olverQ ν μ (x+(s:ℂ)*I*ε)) (𝓝[>] (0:ℝ))
      (𝓝 (exp ((s:ℂ)*μ*π*I/2)/Gamma (ν+μ+1)*(ferrersQ ν μ x-(s:ℂ)*π*I/2*ferrersP ν μ x))) := by
  have hxD : (x:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨hx.1, hx.2⟩
  have hz : Tendsto (fun ε : ℝ => (x:ℂ)+(s:ℂ)*I*ε) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)) := by
    have : Continuous (fun ε : ℝ => (x:ℂ)+(s:ℂ)*I*ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcont : ContinuousAt (olverQSide s ν μ) (x:ℂ) :=
    (analyticAt_const.mul ((ferrersQCont_analytic ν μ _ hxD).sub
      (analyticAt_const.mul (ferrersPCont_analytic ν μ _ hxD)))).continuousAt
  have hlim := hcont.tendsto.comp hz
  have hval : olverQSide s ν μ x = exp ((s:ℂ)*μ*π*I/2)/Gamma (ν+μ+1)*
      (ferrersQ ν μ x-(s:ℂ)*π*I/2*ferrersP ν μ x) := by
    rw [olverQSide, ferrersQCont_ofReal, ferrersPCont_ofReal ν μ hx]
  rw [hval] at hlim
  refine hlim.congr' ?_
  have hD : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), (x:ℂ)+(s:ℂ)*I*ε ∈ Metric.ball (0:ℂ) 1 :=
    hz.eventually (Metric.isOpen_ball.mem_nhds hxD)
  filter_upwards [hD, self_mem_nhdsWithin] with ε hεD hε
  have him : 0 < s*((x:ℂ)+(s:ℂ)*I*ε).im := by
    have : ((x:ℂ)+(s:ℂ)*I*ε).im = s*ε := by simp
    rw [this]
    rcases hs with rfl | rfl <;> simp <;> exact hε
  exact (olverQ_eq_olverQSide hs hr hεD him).symm

/-- For `s = ±1`, `cos θ - s i sin θ = e^{-sθi}`. -/
theorem cos_sub_mul_I_mul_sin_eq_exp {s : ℝ} (hs : s = 1 ∨ s = -1) (θ : ℂ) :
    cos θ-(s:ℂ)*I*sin θ = exp (-(s:ℂ)*θ*I) := by
  rcases hs with rfl | rfl
  · rw [show -((1:ℝ):ℂ)*θ*I = (-θ)*I by push_cast; ring, exp_mul_I, cos_neg, sin_neg]
    push_cast; ring
  · rw [show -((-1:ℝ):ℂ)*θ*I = θ*I by push_cast; ring, exp_mul_I]
    push_cast; ring

/-- The right side of DLMF 14.23.3, continued into the unit disk. -/
@[expose]
noncomputable def olverQSideHyp (s : ℝ) (ν μ z : ℂ) : ℂ :=
  exp (-(s:ℂ)*ν*π*I/2)*(π:ℂ)^(3/2:ℂ)*(1-z^2)^(μ/2)*((2:ℂ)^(ν+1))⁻¹*
    (z*regularizedGaussHypergeometric ((μ-ν+1)/2) ((ν+μ+2)/2) (3/2)
        (z^2)*((Gamma ((ν-μ+1)/2))⁻¹*(Gamma ((ν+μ+1)/2))⁻¹)-
      (s:ℂ)*I*regularizedGaussHypergeometric ((μ-ν)/2) ((ν+μ+1)/2) (1/2)
          (z^2)*((Gamma ((ν-μ+2)/2))⁻¹*(Gamma ((ν+μ+2)/2))⁻¹))

/-- The defining equation of `olverQSideHyp`. -/
theorem olverQSideHyp_def (s : ℝ) (ν μ z : ℂ) :
    olverQSideHyp s ν μ z =
      exp (-(s:ℂ)*ν*π*I/2)*(π:ℂ)^(3/2:ℂ)*(1-z^2)^(μ/2)*((2:ℂ)^(ν+1))⁻¹*
        (z*regularizedGaussHypergeometric ((μ-ν+1)/2) ((ν+μ+2)/2) (3/2)
            (z^2)*((Gamma ((ν-μ+1)/2))⁻¹*(Gamma ((ν+μ+1)/2))⁻¹)-
          (s:ℂ)*I*regularizedGaussHypergeometric ((μ-ν)/2) ((ν+μ+1)/2) (1/2)
              (z^2)*((Gamma ((ν-μ+2)/2))⁻¹*(Gamma ((ν+μ+2)/2))⁻¹)) := rfl

/-- `olverQSideHyp s ν μ` is analytic on the open unit disk. -/
theorem olverQSideHyp_analytic (s : ℝ) (ν μ : ℂ) :
    AnalyticOnNhd ℂ (olverQSideHyp s ν μ) (Metric.ball (0:ℂ) 1) := by
  intro z hz
  obtain ⟨-, -, -, hsl, hc⟩ := mem_slitPlane_and_cutPlane_of_mem_ball hz
  have hW : AnalyticAt ℂ (fun w : ℂ => (1-w^2)^(μ/2)) z :=
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ => 1-w^2) z).cpow analyticAt_const hsl
  have hG1 : AnalyticAt ℂ
      (fun w : ℂ => regularizedGaussHypergeometric ((μ-ν+1)/2) ((ν+μ+2)/2) (3/2) (w^2)) z :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ hc).comp_of_eq (by fun_prop) rfl
  have hG2 : AnalyticAt ℂ
      (fun w : ℂ => regularizedGaussHypergeometric ((μ-ν)/2) ((ν+μ+1)/2) (1/2) (w^2)) z :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ hc).comp_of_eq (by fun_prop) rfl
  unfold olverQSideHyp
  exact ((analyticAt_const.mul hW).mul analyticAt_const).mul
    (((analyticAt_id.mul hG1).mul analyticAt_const).sub
        ((analyticAt_const.mul hG2).mul analyticAt_const))

/-- For `|z| < 1`, `μ ↦ olverQSideHyp s ν μ z` is continuous. -/
theorem continuous_olverQSideHyp_order (s : ℝ) (ν : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) :
    Continuous fun μ => olverQSideHyp s ν μ z := by
  obtain ⟨-, -, -, hsl, hc⟩ := mem_slitPlane_and_cutPlane_of_mem_ball hz
  have hne := slitPlane_ne_zero hsl
  have pw : Continuous fun μ : ℂ => (1-z^2)^(μ/2) := (continuous_const_cpow' hne).comp (by fun_prop)
  have g1 := (differentiable_regularizedGaussHypergeometric_comp (A := fun μ : ℂ => (μ-ν+1)/2)
      (B := fun μ : ℂ => (ν+μ+2)/2)
    (C := fun _ : ℂ => 3/2) (by fun_prop) (by fun_prop) (by fun_prop) hc).continuous
  have g2 := (differentiable_regularizedGaussHypergeometric_comp (A := fun μ : ℂ => (μ-ν)/2)
      (B := fun μ : ℂ => (ν+μ+1)/2)
    (C := fun _ : ℂ => 1/2) (by fun_prop) (by fun_prop) (by fun_prop) hc).continuous
  have i1 := continuous_recip_Gamma.comp (by fun_prop : Continuous fun μ : ℂ => (ν-μ+1)/2)
  have i2 := continuous_recip_Gamma.comp (by fun_prop : Continuous fun μ : ℂ => (ν+μ+1)/2)
  have i3 := continuous_recip_Gamma.comp (by fun_prop : Continuous fun μ : ℂ => (ν-μ+2)/2)
  have i4 := continuous_recip_Gamma.comp (by fun_prop : Continuous fun μ : ℂ => (ν+μ+2)/2)
  unfold olverQSideHyp
  exact ((continuous_const.mul pw).mul continuous_const).mul
    (((continuous_const.mul g1).mul (i1.mul i2)).sub ((continuous_const.mul g2).mul (i3.mul i4)))

/-- `π^{3/2} = π √π` (complex power). -/
theorem pi_cpow_three_halves : (π:ℂ)^(3/2:ℂ) = π*Real.sqrt π := by
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (3/2:ℂ) = 1+((1/2:ℝ):ℂ) by push_cast; norm_num, cpow_add _ _ hpi, cpow_one,
    ← ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]

/-- For `s = ±1`, `ν + μ` not a negative integer and `-1 < y < 1`, `olverQSide s ν μ y =
olverQSideHyp s ν μ y`. -/
theorem olverQSide_eq_hyp_real {s : ℝ} (hs : s = 1 ∨ s = -1) {ν μ : ℂ} (h : LegendreQRegular ν μ)
    {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1) : olverQSide s ν μ y = olverQSideHyp s ν μ y := by
  obtain ⟨ha, hb⟩ := legendre_Gamma_half_ne_zero h
  have hc := ferrers_sq_mem_cutPlane hy
  have hne := slitPlane_ne_zero (ferrers_one_sub_sq_mem_slitPlane hy)
  have hE : ferrersEven ν μ y =
      (1-(y:ℂ)^2)^(μ/2)*regularizedGaussHypergeometric ((μ-ν)/2) ((ν+μ+1)/2) (1/2) ((y:ℂ)^2) := by
    unfold ferrersEven
    rw [regularizedGaussHypergeometric_euler _ _ _ hc, regularizedGaussHypergeometric_symm _ _ _ hc,
      show (1/2:ℂ) - -(ν+μ)/2 - (ν-μ+1)/2 = μ by ring, show (1/2:ℂ) - (ν-μ+1)/2 = (μ-ν)/2 by ring,
      show (1/2:ℂ) - -(ν+μ)/2 = (ν+μ+1)/2 by ring, ← mul_assoc, ← cpow_add _ _ hne]
    ring_nf
  have hO : ferrersOdd ν μ y =
      y*((1-(y:ℂ)^2)^(μ/2)*regularizedGaussHypergeometric ((μ-ν+1)/2) ((ν+μ+2)/2) (3/2)
          ((y:ℂ)^2)) := by
    unfold ferrersOdd
    rw [regularizedGaussHypergeometric_euler _ _ _ hc, regularizedGaussHypergeometric_symm _ _ _ hc,
      show (3/2:ℂ) - (1-ν-μ)/2 - (ν-μ+2)/2 = μ by ring, show (3/2:ℂ) - (ν-μ+2)/2 =
                                                    (μ-ν+1)/2 by ring,
      show (3/2:ℂ) - (1-ν-μ)/2 = (ν+μ+2)/2 by ring, ← mul_assoc ((1-(y:ℂ)^2)^(-μ/2)),
                                                ← cpow_add _ _ hne]
    ring_nf
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have e := pi_mul_inv_Gamma_mul_inv_Gamma_eq_cos (ν+μ)
  rw [show (1-(ν+μ))/2 = (1-ν-μ)/2 by ring] at e
  have o := pi_mul_inv_Gamma_mul_inv_Gamma_eq_neg_sin (ν+μ)
  have r1 : (Gamma ((1-ν-μ)/2))⁻¹ = cos ((ν+μ)*π/2)*Gamma ((ν+μ+1)/2)/π := by
    rw [← e]; field_simp
  have r2 : (Gamma (-(ν+μ)/2))⁻¹ = -sin ((ν+μ)*π/2)*Gamma ((ν+μ+2)/2)/π := by
    rw [show -sin ((ν+μ)*π/2) =
        π*((Gamma (-(ν+μ)/2))⁻¹*(Gamma ((ν+μ+2)/2))⁻¹) from o.symm]; field_simp
  have hX : exp (-(s:ℂ)*ν*π*I/2) =
      exp ((s:ℂ)*μ*π*I/2)*(cos ((ν+μ)*π/2)-(s:ℂ)*I*sin ((ν+μ)*π/2)) := by
    rw [cos_sub_mul_I_mul_sin_eq_exp hs, ← exp_add]; congr 1; ring
  have hsq : (Real.sqrt π:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  unfold olverQSide olverQSideHyp
  rw [ferrersQCont_ofReal, ferrersPCont_ofReal ν μ hy, ferrersQ_even_odd,
      ferrersP_even_odd ν μ hy, r1, r2,
    hE, hO, Gamma_add_add_one_eq_duplication, hX, pi_cpow_three_halves, cpow_add _ _ two_ne_zero,
        cpow_one]
  generalize (1-(y:ℂ)^2)^(μ/2) = U
  generalize regularizedGaussHypergeometric ((μ-ν)/2) ((ν+μ+1)/2) (1/2) ((y:ℂ)^2) = F1
  generalize regularizedGaussHypergeometric ((μ-ν+1)/2) ((ν+μ+2)/2) (3/2) ((y:ℂ)^2) = F3
  generalize (Gamma ((ν-μ+2)/2))⁻¹ = gc
  generalize (Gamma ((ν-μ+1)/2))⁻¹ = gd
  generalize Gamma ((ν+μ+1)/2) = ga at ha
  generalize Gamma ((ν+μ+2)/2) = gb at hb
  generalize exp ((s:ℂ)*μ*π*I/2) = X
  generalize cos ((ν+μ)*π/2) = cb
  generalize sin ((ν+μ)*π/2) = sb
  have h2m : (2:ℂ)^μ ≠ 0 := by simp
  have h2n : (2:ℂ)^ν ≠ 0 := by simp
  generalize (2:ℂ)^μ = T at h2m
  generalize (2:ℂ)^ν = N at h2n
  generalize (Real.sqrt π:ℂ) = S at hsq
  rcases hs with rfl | rfl
  · push_cast
    linear_combination (norm := (field_simp; ring)) (X*π*S/(2*N)*gc*(U*F1)/gb*(-sb))*I_sq
  · push_cast
    linear_combination (norm := (field_simp; ring)) (X*π*S/(2*N)*gc*(U*F1)/gb*(-sb))*I_sq

end DLMF.Legendre
end
