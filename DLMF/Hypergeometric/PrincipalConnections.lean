/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.Hypergeometric.Basic.ParameterContinuity
import DLMFMathlib.Analysis.Complex.IntegerLattice
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Hypergeometric.Solutions.Connections
import DLMFMathlib.Analysis.Complex.NonInteger

/-!
# Principal Gauss connection formulas and resonant limits

The regularized normalization permits all lower parameters. Clearing the sine
factor gives an entire-parameter identity; the quotient has the prescribed
removable limit when exponent differences are integers. Full common principal
cut domains are used.
Source: Kristensson, *Second Order Differential Equations*, Chapter 5,
Theorem 5.5, pp. 84–86, and §5.6.1, pp. 89–90; DLMF 15.8.2, 15.8.4.

The proofs combine Mathlib's analytic identity principle with the local Gauss
and Pfaff formulas. Negative-real arguments fix the principal power factors
by positive-real multiplication before analytic continuation.

## Main results

* `atInfinity_def`: The explicit two terms of the infinity connection expression
* `atOne_def`: The explicit two terms of the connection expression at one
* `regularizedGaussHypergeometric_connection_inv`: The full principal infinity connection formula
  with its sine factor cleared
* `regularizedGaussHypergeometric_eq_connection_inv`
* `tendsto_connection_inv`: The whole infinity connection expression has the correct removable
  parameter limit, including all integer upper-parameter differences and denominator Gamma poles
* `regularizedGaussHypergeometric_connection_one_sub`: The full principal zero-to-one connection
  formula with its sine factor cleared
* `regularizedGaussHypergeometric_eq_connection_one_sub`: The nonresonant connection quotient at one
  on the complete common principal cut domain
* `tendsto_connection_one_sub`: The complete connection expression at one has the prescribed
  removable limit at every parameter, including integer exponent differences
-/

public noncomputable section

open Complex Filter
open scoped Real Topology

namespace DLMF.Hypergeometric.GaussConnection

/-- The principal connection expression at infinity, before taking removable
integer-exponent-difference limits. Kristensson, Theorem 5.5, pp. 84–86. -/
@[expose]
def atInfinity (a b c z : ℂ) : ℂ :=
  Real.pi / sin (Real.pi * (b - a)) *
    ((-z) ^ (-a) * regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹ /
      (Gamma b * Gamma (c - a)) -
      (-z) ^ (-b) * regularizedGaussHypergeometric b (1 + b - c) (1 + b - a) z⁻¹ /
        (Gamma a * Gamma (c - b)))

/-- The explicit two terms of the infinity connection expression. -/
theorem atInfinity_def (a b c z : ℂ) : atInfinity a b c z =
    Real.pi / sin (Real.pi * (b - a)) *
      ((-z) ^ (-a) * regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹ /
        (Gamma b * Gamma (c - a)) -
        (-z) ^ (-b) * regularizedGaussHypergeometric b (1 + b - c) (1 + b - a) z⁻¹ /
          (Gamma a * Gamma (c - b))) := rfl

/-- The principal connection expression at one. Kristensson, Chapter 5,
§5.6.1, pp. 89–90. Integer exponent differences require its parameter limit. -/
@[expose]
def atOne (a b c z : ℂ) : ℂ :=
  Real.pi / sin (Real.pi * (c - a - b)) *
    (regularizedGaussHypergeometric a b (1 + a + b - c) (1 - z) /
      (Gamma (c - a) * Gamma (c - b)) -
      (1 - z) ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - z) /
          (Gamma a * Gamma b))

/-- The explicit two terms of the connection expression at one. -/
theorem atOne_def (a b c z : ℂ) : atOne a b c z =
    Real.pi / sin (Real.pi * (c - a - b)) *
      (regularizedGaussHypergeometric a b (1 + a + b - c) (1 - z) /
        (Gamma (c - a) * Gamma (c - b)) -
        (1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - z) /
            (Gamma a * Gamma b)) := rfl

end DLMF.Hypergeometric.GaussConnection

namespace DLMF.Hypergeometric

/-- The principal inverse connection identity on the negative real ray below `-1`. -/
private theorem regularizedGaussHypergeometric_connection_inv_of_real_neg
    (a b c : ℂ) {x : ℝ} (hx : 1 < x) :
    sin (Real.pi * (b - a)) / Real.pi * regularizedGaussHypergeometric a b c (-(x : ℂ)) =
      (x : ℂ) ^ (-a) * regularizedGaussHypergeometric a (1 + a - c) (1 + a - b)
        (-(x : ℂ))⁻¹ / (Gamma b * Gamma (c - a)) -
        (x : ℂ) ^ (-b) * regularizedGaussHypergeometric b (1 + b - c) (1 + b - a)
          (-(x : ℂ))⁻¹ / (Gamma a * Gamma (c - b)) := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < x + 1 := by linarith
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have hpC : ((x + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hpC' : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast hp.ne'
  let u : ℂ := ((x / (x + 1) : ℝ) : ℂ)
  let v : ℂ := ((1 / (x + 1) : ℝ) : ℂ)
  have hu : ‖u‖ < 1 := by
    simp only [u, norm_real, Real.norm_of_nonneg (div_nonneg hx0.le hp.le)]
    rw [div_lt_one hp]
    linarith
  have hv : ‖v‖ < 1 := by
    simp only [v, norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hp.le)]
    rw [div_lt_one hp]
    linarith
  have hw : ‖(-(x : ℂ))⁻¹‖ < 1 := by
    rw [norm_inv, norm_neg, norm_real, Real.norm_of_nonneg hx0.le, inv_lt_one₀ hx0]
    exact hx
  have h1u : 1 - u = v := by dsimp only [u, v]; push_cast; field_simp [hpC']; ring
  have h1v : 1 - v = u := by dsimp only [u, v]; push_cast; field_simp [hpC']; ring
  have hmap : v / (v - 1) = (-(x : ℂ))⁻¹ := by
    rw [show v - 1 = -u by linear_combination -h1v]
    dsimp only [u, v]
    push_cast
    field_simp [hxC, hpC']
  have hzcut : -(x : ℂ) ∈ cutPlane := by
    apply mem_cutPlane.mpr
    rw [show (1 : ℂ) - -(x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.mpr (by linarith)
  have H0 := regularizedGaussHypergeometric_pfaff a b c hzcut
  have hzu : -(x : ℂ) / (-(x : ℂ) - 1) = u := by
    rw [show -(x : ℂ) - 1 = -((x : ℂ) + 1) by ring, div_neg, neg_div, neg_neg]
    dsimp only [u]
    push_cast
    rfl
  rw [show (1 : ℂ) - -(x : ℂ) = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
    hzu, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hu] at H0
  have H := regularized_connection_one_sub a (c - b) c hu (by rwa [h1u])
  rw [h1u, show c - a - (c - b) = b - a by ring,
    show a + (c - b) - c + 1 = 1 + a - b by ring,
    show c - (c - b) = b by ring,
    show b - a + 1 = 1 + b - a by ring,
    regularizedGaussHGFun_symm (c - a) b] at H
  have P1 := regularized_pfaff a (c - b) (1 + a - b) hv (by rwa [hmap])
  have P2 := regularized_pfaff b (c - a) (1 + b - a) hv (by rwa [hmap])
  rw [hmap, h1v, show (1 + a - b) - (c - b) = 1 + a - c by ring] at P1
  rw [hmap, h1v, show (1 + b - a) - (c - a) = 1 + b - c by ring] at P2
  rw [P1, P2] at H
  have hpowA (t : ℂ) : ((x + 1 : ℝ) : ℂ) ^ (-t) * u ^ (-t) = (x : ℂ) ^ (-t) := by
    dsimp only [u]
    rw [← mul_cpow_ofReal_nonneg hp.le (div_nonneg hx0.le hp.le)]
    congr 1
    push_cast
    field_simp
  have hpowV : v ^ (b - a) = ((x + 1 : ℝ) : ℂ) ^ (a - b) := by
    dsimp only [v]
    rw [Complex.ofReal_div, Complex.ofReal_one, one_div, inv_cpow_ofReal_nonneg hp.le,
      show a - b = -(b - a) by ring, cpow_neg]
  have hpowB : ((x + 1 : ℝ) : ℂ) ^ (-a) * v ^ (b - a) * u ^ (-b) =
      (x : ℂ) ^ (-b) := by
    rw [hpowV, ← cpow_add _ _ hpC, show -a + (a - b) = -b by ring]
    exact hpowA b
  rw [H0, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw]
  calc _ = ((x + 1 : ℝ) : ℂ) ^ (-a) *
      (sin (Real.pi * (b - a)) / Real.pi * regularizedGaussHGFun a (c - b) c u) := by ring
    _ = _ := by
      rw [H]
      linear_combination
        (regularizedGaussHGFun a (1 + a - c) (1 + a - b) (-(x : ℂ))⁻¹ /
          (Gamma b * Gamma (c - a))) * hpowA a -
        (regularizedGaussHGFun b (1 + b - c) (1 + b - a) (-(x : ℂ))⁻¹ /
          (Gamma a * Gamma (c - b))) * hpowB

/-- The full principal infinity connection formula with its sine factor cleared.
All parameters are allowed; at resonances both sides vanish before the removable
quotient is taken. Kristensson, Theorem 5.5, pp. 84–86; DLMF 15.8.2. -/
theorem regularizedGaussHypergeometric_connection_inv (a b c : ℂ) {z : ℂ}
    (hz : -z ∈ slitPlane) :
    sin (Real.pi * (b - a)) / Real.pi * regularizedGaussHypergeometric a b c z =
      (-z) ^ (-a) * regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹ /
        (Gamma b * Gamma (c - a)) -
        (-z) ^ (-b) * regularizedGaussHypergeometric b (1 + b - c) (1 + b - a) z⁻¹ /
          (Gamma a * Gamma (c - b)) := by
  have cutPlane_of_neg_mem_slitPlane {w : ℂ} (hw : -w ∈ slitPlane) : w ∈ cutPlane := by
    apply mem_cutPlane.mpr
    rw [mem_slitPlane_iff] at hw ⊢
    simp only [neg_re, neg_im, sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero] at hw ⊢
    rcases hw with h | h
    · left; linarith
    · exact Or.inr h
  have neg_inv_mem_slitPlane {w : ℂ} (hw : -w ∈ slitPlane) : -w⁻¹ ∈ slitPlane := by
    have hw0 : w ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hw)
    rw [mem_slitPlane_iff] at hw ⊢
    simp only [neg_re, neg_im, neg_ne_zero] at hw ⊢
    by_cases hi : w.im = 0
    · have hr : w.re < 0 := by simpa only [hi, ne_self_iff_false, or_false, neg_pos] using hw
      left
      rw [inv_re]
      exact neg_pos.mpr (div_neg_of_neg_of_pos hr (normSq_pos.mpr hw0))
    · right
      rw [inv_im]
      exact div_ne_zero (neg_ne_zero.mpr hi) (normSq_pos.mpr hw0).ne'
  let U : Set ℂ := {w | -w ∈ slitPlane}
  let F : ℂ → ℂ := fun w => sin (Real.pi * (b - a)) / Real.pi *
    regularizedGaussHypergeometric a b c w
  let G : ℂ → ℂ := fun w =>
    (-w) ^ (-a) * regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) w⁻¹ /
      (Gamma b * Gamma (c - a)) -
      (-w) ^ (-b) * regularizedGaussHypergeometric b (1 + b - c) (1 + b - a) w⁻¹ /
        (Gamma a * Gamma (c - b))
  have hstar : StarConvex ℝ (-1 : ℂ) U := by
    intro y hy s t hs ht hst
    have h := starConvex_one_slitPlane hy hs ht hst
    dsimp only [U, Set.mem_ofPred_eq]
    convert h using 1
    simp only [Complex.real_smul]
    ring
  have hc : (-1 : ℂ) ∈ U := by simpa only [U, Set.mem_ofPred_eq, neg_neg] using one_mem_slitPlane
  have hconn := (hstar.isPathConnected hc).isConnected.isPreconnected
  have hF : AnalyticOnNhd ℂ F U := fun w hw =>
    analyticAt_const.mul (analyticAt_regularizedGaussHypergeometric a b c
      (cutPlane_of_neg_mem_slitPlane hw))
  have hG : AnalyticOnNhd ℂ G U := by
    intro w hw
    have hw0 : w ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hw)
    have hi : AnalyticAt ℂ (fun v : ℂ => v⁻¹) w := analyticAt_id.inv hw0
    have hcut := cutPlane_of_neg_mem_slitPlane (neg_inv_mem_slitPlane hw)
    have hG₁ := (analyticAt_regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) hcut).comp hi
    have hG₂ := (analyticAt_regularizedGaussHypergeometric b (1 + b - c) (1 + b - a) hcut).comp hi
    exact (((analyticAt_id.neg.cpow analyticAt_const hw).mul hG₁).div_const).sub
      (((analyticAt_id.neg.cpow analyticAt_const hw).mul hG₂).div_const)
  let s : ℕ → ℂ := fun n => -((2 + (((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
  have hseqR : Tendsto (fun n : ℕ => -(2 + (((n + 1 : ℕ) : ℝ))⁻¹)) atTop (𝓝 (-2 : ℝ)) := by
    have hi := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [add_zero, Function.comp_def] using (hi.const_add 2).neg
  have hseq : Tendsto s atTop (𝓝 (-2 : ℂ)) := by
    have ht := continuous_ofReal.continuousAt.tendsto.comp hseqR
    simpa only [Function.comp_def, Complex.ofReal_neg, Complex.ofReal_ofNat] using ht
  have hne (n : ℕ) : s n ≠ -2 := by
    intro he
    have heC : ((2 + (((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
      apply neg_injective
      simpa only [s, Complex.ofReal_ofNat] using he
    have heR := Complex.ofReal_injective heC
    have hp : 0 < (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith
  have hseqNE : Tendsto s atTop (𝓝[≠] (-2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hseq, Eventually.of_forall fun n => ?_⟩
    exact hne n
  have heq (n : ℕ) : F (s n) = G (s n) := by
    simpa only [F, G, s, neg_neg] using
      regularizedGaussHypergeometric_connection_inv_of_real_neg a b c
      (x := 2 + (((n + 1 : ℕ) : ℝ))⁻¹) (by
        have hp : 0 < (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
        linarith)
  have hcenter : (-2 : ℂ) ∈ U := by norm_num [U, mem_slitPlane_iff]
  exact hF.eqOn_of_preconnected_of_frequently_eq hG hconn hcenter
    (hseqNE.frequently (Eventually.of_forall heq).frequently) hz

/-- The infinity connection quotient is exactly the principal continued Gauss
function at noninteger upper-parameter difference, on the whole stated cut.
Kristensson, Theorem 5.5, pp. 84–86. -/
theorem regularizedGaussHypergeometric_eq_connection_inv (a b c : ℂ)
    (hab : ∀ k : ℤ, b - a ≠ (k : ℂ)) {z : ℂ} (hz : -z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z = GaussConnection.atInfinity a b c z := by
  have hsin := sin_pi_mul_ne_zero_of_not_int hab
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := regularizedGaussHypergeometric_connection_inv a b c hz
  dsimp only [GaussConnection.atInfinity]
  field_simp [hsin, hπ] at h ⊢
  linear_combination h

/-- The whole infinity connection expression has the correct removable parameter
limit, including all integer upper-parameter differences and denominator Gamma
poles. The two summands are combined before taking the limit. Kristensson,
Chapter 5, §5.5, pp. 84–88. -/
theorem tendsto_connection_inv (a b c : ℂ) {z : ℂ} (hz : -z ∈ slitPlane) :
    Tendsto (fun v : ℂ => GaussConnection.atInfinity a v c z) (𝓝[≠] b)
      (𝓝 (regularizedGaussHypergeometric a b c z)) := by
  have hcut : z ∈ cutPlane := by
    apply mem_cutPlane.mpr
    rw [mem_slitPlane_iff] at hz ⊢
    simp only [neg_re, neg_im, sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero] at hz ⊢
    rcases hz with h | h
    · left; linarith
    · exact Or.inr h
  have ht : Tendsto (fun v : ℂ => v - a) (𝓝[≠] b) (𝓝[≠] (b - a)) := by
    simpa only [Homeomorph.map_punctured_nhds_eq] using!
      (Filter.tendsto_map (f := Homeomorph.subRight a) (x := 𝓝[≠] b))
  have heq : (fun v : ℂ => regularizedGaussHypergeometric a v c z) =ᶠ[𝓝[≠] b]
      (fun v : ℂ => GaussConnection.atInfinity a v c z) := by
    filter_upwards [ht.eventually (eventually_mem_integerComplement_nhdsNE (b - a))] with v hv
    exact regularizedGaussHypergeometric_eq_connection_inv a v c
      (forall_of_mem_integerComplement hv) hz
  exact ((continuousAt_regularizedGaussHypergeometric_upper_parameter a b c hcut).tendsto.mono_left
    nhdsWithin_le_nhds).congr' heq

/-- The full principal zero-to-one connection formula with its sine factor
cleared. Both principal arguments remain in their cut planes. Kristensson,
Chapter 5, §5.6.1, pp. 89–90; DLMF 15.8.4. -/
theorem regularizedGaussHypergeometric_connection_one_sub (a b c : ℂ) {z : ℂ}
    (hz : z ∈ cutPlane) (h₁z : 1 - z ∈ cutPlane) :
    sin (Real.pi * (c - a - b)) / Real.pi * regularizedGaussHypergeometric a b c z =
      regularizedGaussHypergeometric a b (1 + a + b - c) (1 - z) /
        (Gamma (c - a) * Gamma (c - b)) -
        (1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - z) /
            (Gamma a * Gamma b) := by
  let U : Set ℂ := slitPlane ∩ cutPlane
  let F : ℂ → ℂ := fun w => sin (Real.pi * (c - a - b)) / Real.pi *
    regularizedGaussHypergeometric a b c w
  let G : ℂ → ℂ := fun w =>
    regularizedGaussHypergeometric a b (1 + a + b - c) (1 - w) /
      (Gamma (c - a) * Gamma (c - b)) -
      (1 - w) ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (1 + c - a - b) (1 - w) /
          (Gamma a * Gamma b)
  have hUo : IsOpen U := isOpen_slitPlane.inter isOpen_cutPlane
  have hhalfSlit : (1 / 2 : ℂ) ∈ slitPlane := by
    norm_num [Complex.mem_slitPlane_iff]
  have hhalfU : (1 / 2 : ℂ) ∈ U := by
    refine ⟨hhalfSlit, ?_⟩
    simpa only [cutPlane, Set.mem_ofPred_eq, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] using hhalfSlit
  have hstarSlit : StarConvex ℝ (1 / 2 : ℂ) slitPlane := by
    convert starConvex_ofReal_slitPlane (by norm_num : (0 : ℝ) < 1 / 2) using 1; norm_num
  have hstarCut : StarConvex ℝ (1 / 2 : ℂ) cutPlane := by
    intro y hy s t hs ht hst
    have h := hstarSlit hy hs ht hst
    dsimp only [cutPlane, Set.mem_ofPred_eq]
    convert h using 1
    simp only [Complex.real_smul]
    have hstC : (s : ℂ) + t = 1 := by exact_mod_cast hst
    linear_combination -hstC
  have hUc : IsPreconnected U :=
    (hstarSlit.inter hstarCut).isPathConnected
      hhalfU |>.isConnected.isPreconnected
  have hF : AnalyticOnNhd ℂ F U :=
    analyticOnNhd_const.mul ((analyticOnNhd_regularizedGaussHypergeometric a b c).mono
      Set.inter_subset_right)
  have hpow : AnalyticOnNhd ℂ (fun w : ℂ => (1 - w) ^ (c - a - b)) U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro w hw
    exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const
      (c := c - a - b) hw.2).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ G U := by
    intro w hw
    have harg : AnalyticAt ℂ (fun v : ℂ => 1 - v) w := analyticAt_const.sub analyticAt_id
    have hargCut : 1 - w ∈ cutPlane := by
      simpa only [mem_cutPlane, sub_sub_cancel] using hw.1
    have hG₁ := (analyticAt_regularizedGaussHypergeometric a b (1 + a + b - c)
      hargCut).comp harg
    have hG₂ := (analyticAt_regularizedGaussHypergeometric (c - a) (c - b)
      (1 + c - a - b) hargCut).comp harg
    exact hG₁.div_const.sub (((hpow w hw).mul hG₂).div_const)
  have hevent : F =ᶠ[𝓝 (1 / 2 : ℂ)] G := by
    filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
    have hw' : ‖w - (1 / 2 : ℂ)‖ < 1 / 4 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have hhalfNorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hwnorm : ‖w‖ < 1 := by
      calc ‖w‖ = ‖(w - (1 / 2 : ℂ)) + 1 / 2‖ := by congr 1; ring
        _ ≤ ‖w - (1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ < 1 := by rw [hhalfNorm]; linarith
    have h₁wnorm : ‖1 - w‖ < 1 := by
      calc ‖1 - w‖ = ‖(1 / 2 : ℂ) - (w - 1 / 2)‖ := by congr 1; ring
        _ ≤ ‖(1 / 2 : ℂ)‖ + ‖w - (1 / 2 : ℂ)‖ := norm_sub_le _ _
        _ < 1 := by rw [hhalfNorm]; linarith
    dsimp only [F, G]
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun a b c hwnorm,
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun a b
        (1 + a + b - c) h₁wnorm,
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun (c - a) (c - b)
        (1 + c - a - b) h₁wnorm,
      show (1 : ℂ) + a + b - c = a + b - c + 1 by ring,
      show (1 : ℂ) + c - a - b = c - a - b + 1 by ring]
    have h := regularized_connection_one_sub a b c hwnorm h₁wnorm
    linear_combination h
  have hzU : z ∈ U := by
    refine ⟨?_, hz⟩
    simpa only [mem_cutPlane, sub_sub_cancel] using h₁z
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hUc hhalfU hevent hzU

/-- The nonresonant connection quotient at one on the complete common principal
cut domain. Kristensson, Chapter 5, §5.6.1, pp. 89–90. -/
theorem regularizedGaussHypergeometric_eq_connection_one_sub (a b c : ℂ)
    (habc : ∀ k : ℤ, c - a - b ≠ (k : ℂ)) {z : ℂ}
    (hz : z ∈ cutPlane) (h₁z : 1 - z ∈ cutPlane) :
    regularizedGaussHypergeometric a b c z = GaussConnection.atOne a b c z := by
  have hsin := sin_pi_mul_ne_zero_of_not_int habc
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := regularizedGaussHypergeometric_connection_one_sub a b c hz h₁z
  dsimp only [GaussConnection.atOne]
  field_simp [hsin, hπ] at h ⊢
  linear_combination h

/-- The complete connection expression at one has the prescribed removable
limit at every parameter, including integer exponent differences. This avoids
assigning separate finite values to two divergent Gamma terms. Kristensson,
Chapter 5, §5.6.1, pp. 89–90. -/
theorem tendsto_connection_one_sub (a b c : ℂ) {z : ℂ}
    (hz : z ∈ cutPlane) (h₁z : 1 - z ∈ cutPlane) :
    Tendsto (fun v : ℂ => GaussConnection.atOne a v c z) (𝓝[≠] b)
      (𝓝 (regularizedGaussHypergeometric a b c z)) := by
  have ht : Tendsto (fun v : ℂ => c - a - v) (𝓝[≠] b) (𝓝[≠] (c - a - b)) := by
    simpa only [Homeomorph.map_punctured_nhds_eq] using!
      (Filter.tendsto_map (f := Homeomorph.subLeft (c - a)) (x := 𝓝[≠] b))
  have heq : (fun v : ℂ => regularizedGaussHypergeometric a v c z) =ᶠ[𝓝[≠] b]
      (fun v : ℂ => GaussConnection.atOne a v c z) := by
    filter_upwards [ht.eventually (eventually_mem_integerComplement_nhdsNE (c - a - b))] with v hv
    exact regularizedGaussHypergeometric_eq_connection_one_sub a v c
      (forall_of_mem_integerComplement hv) hz h₁z
  exact ((continuousAt_regularizedGaussHypergeometric_upper_parameter a b c hz).tendsto.mono_left
    nhdsWithin_le_nhds).congr' heq

end DLMF.Hypergeometric
