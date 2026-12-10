/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.HomologyCauchy
public import TauCeti.Analysis.Contour.PolarPart.Decomposition
import DLMFMathlib.Analysis.Integral.TailIntegrability
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Cauchy.IntegralFormula
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.Contour.Dixon.FunctionDiff
import TauCeti.Analysis.Contour.Dixon.H1Diff
import TauCeti.Analysis.Contour.Dixon.H2.Bound
import TauCeti.Analysis.Contour.Dixon.H2.Diff
import TauCeti.Analysis.Contour.HigherOrder.Asymptotics
import TauCeti.Analysis.Contour.PerWindow.HigherOrder
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.Analysis.Contour.Winding.Number.Concat
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integration around absolutely continuous curves

Cauchy's theorem and the residue theorem apply to absolutely continuous closed contours that
are null-homologous in the ambient open set. The Dixon-function argument uses local constancy
of the winding number on the complement, and the polar-part decomposition separates the
holomorphic remainder from the pole terms.

The residue proof adapts work of the Tau Ceti contributors in
`TauCeti.Analysis.Contour.Residue.Cycle` and of Chris Birkbeck in
`TauCeti.Analysis.Contour.PolarPart.Decomposition`
to the absolutely continuous winding and integration APIs.
The closing-segment lemmas append a straight return path to a finite contour.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Contour
open scoped Topology Real Interval

namespace Complex.AbsolutelyContinuousContour

private theorem dixonFunction_zero_of_absolutelyContinuous
    {f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b) (hnull : IsNullHomologous γ a b U)
    (w : ℂ) : dixonFunction f U γ a b w = 0 := by
  have hc := hγ.continuousOn
  have hint := hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hD : Differentiable ℂ (dixonFunction f U γ a b) := by
    intro w
    by_cases hw : w ∈ U
    · refine ((differentiableOn_dixonH1 hU hf hc hγU hint).differentiableAt
        (hU.mem_nhds hw)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hw] with w' hw' using dixonFunction_eq_dixonH1 hw'
    · have hnot : w ∈ (γ '' uIcc a b)ᶜ := by
        rintro ⟨t, ht, rfl⟩
        exact hw (hγU t ht)
      have hopen : IsOpen (γ '' uIcc a b)ᶜ :=
        (isCompact_uIcc.image_of_continuousOn hc).isClosed.isOpen_compl
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen w hnot
      have hoff : ∀ t ∈ uIcc a b, γ t ≠ w := fun t ht he => hnot ⟨t, ht, he⟩
      refine (hasDerivAt_dixonH2 (f := f) hc hoff).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds w hε] with w' hw'
      have hW := hγ.windingNumber_eq_of_mem_connectedComponentIn hclosed
        ((convex_ball w ε).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hε)
          hball hw')
      have hOff' : ∀ t ∈ uIcc a b, γ t ≠ w' := fun t ht he => hball hw' ⟨t, ht, he⟩
      rw [isNullHomologous_iff.mp hnull w hw] at hW
      exact dixonFunction_eq_dixonH2_of_windingNumber_zero hc hint
        (cauchy_integrand_intervalIntegrable hf.continuousOn hc hγU hint hOff') hOff' hW
  have hEq : dixonFunction f U γ a b =ᶠ[cocompact ℂ] dixonH2 f γ a b := by
    filter_upwards [hγ.windingNumber_eventually_zero_cocompact hclosed] with t ⟨hn, hw⟩
    have hoff : ∀ s ∈ uIcc a b, γ s ≠ t := fun s hs he => hn ⟨s, hs, he⟩
    exact dixonFunction_eq_dixonH2_of_windingNumber_zero hc hint
      (cauchy_integrand_intervalIntegrable hf.continuousOn hc hγU hint hoff) hoff hw
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  have hg : IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume a b :=
    hint.continuousOn_mul (hf.continuousOn.comp hc hγU)
  exact hD.apply_eq_of_tendsto_cocompact w
    ((dixonH2_tendsto_zero_of_integrable (fun t ht => hR t (uIoc_subset_uIcc ht)) hg).congr'
      hEq.symm)

/-- A holomorphic function has zero integral on a null-homologous absolutely continuous loop. -/
theorem integral_eq_zero_of_nullHomologous {f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b) (hnull : IsNullHomologous γ a b U) :
    ∫ t in a..b, deriv γ t • f (γ t) = 0 := by
  have hc := hγ.continuousOn
  have hint := hγ.intervalIntegrable_deriv_of_finiteDimensional
  have : PathConnectedSpace ℂ := IsTopologicalAddGroup.pathConnectedSpace
  obtain ⟨w, hw, hoff⟩ := exists_mem_off_curve hU hc hγU
  have hg : DifferentiableOn ℂ (fun z => (z - w) * f z) U := by fun_prop
  exact intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero hc w hw hoff
    (dixonFunction_zero_of_absolutelyContinuous hU hg hγ hγU hclosed hnull w)
    (hint.smul_continuousOn (hf.continuousOn.comp hc hγU))
    (intervalIntegrable_inv_sub_mul_deriv hc hoff hint)

private theorem integral_deriv_smul_deriv_comp_eq_sub
    {G : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hU : IsOpen U) (hG : DifferentiableOn ℂ G U)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) :
    ∫ t in a..b, deriv γ t • deriv G (γ t) = G (γ b) - G (γ a) := by
  have hGγ : AbsolutelyContinuousOnInterval (G ∘ γ) a b := by
    refine hγ.comp_of_contDiffAt ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ((hG.contDiffOn hU).contDiffAt (hU.mem_nhds (hγU t ht))).restrict_scalars ℝ
  refine hGγ.integral_eq_sub_of_ae_hasDerivAt ?_
  filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht ht'
  have htI := uIoc_subset_uIcc ht'
  exact (hG.differentiableAt (hU.mem_nhds (hγU t htI))).hasDerivAt.scomp t (ht htI).hasDerivAt

private theorem integral_pow_inv_mul_deriv_eq_zero
    {γ : ℝ → ℂ} {s : ℂ} {k : ℕ} (hk : 2 ≤ k) (c : ℂ)
    {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (h_ne : ∀ t ∈ uIcc a b, γ t ≠ s) :
    ∫ t in a..b, c / (γ t - s) ^ k * deriv γ t = 0 := by
  let G := fun z : ℂ => c * (-(↑(k - 1) : ℂ)⁻¹ * ((z - s) ^ (k - 1))⁻¹)
  have hG {z : ℂ} (hz : z ≠ s) : HasDerivAt G (c / (z - s) ^ k) z := by
    simpa only [mul_one_div] using (hasDerivAt_antiderivative_pow_inv hk hz).const_mul c
  have hGdiff : DifferentiableOn ℂ G ({s}ᶜ : Set ℂ) :=
    fun z hz => (hG hz).differentiableAt.differentiableWithinAt
  have hs : ∀ t ∈ uIcc a b, γ t ∈ ({s}ᶜ : Set ℂ) := h_ne
  have h := integral_deriv_smul_deriv_comp_eq_sub hγ isClosed_singleton.isOpen_compl hGdiff hs
  rw [hclosed, sub_self] at h
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans h
  simp only [(hG (h_ne t ht)).deriv, smul_eq_mul, mul_comm]

variable {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ}

set_option maxHeartbeats 800000 in
private theorem intervalIntegral_deriv_smul_polarPart
    (decomp : PolarPartDecomposition f S U) (s : S)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (h_ne : ∀ t ∈ uIcc a b, γ t ≠ (s : ℂ)) :
    ∫ t in a..b, deriv γ t • decomp.polarPart s (γ t)
      = 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b s * residue f s := by
  classical
  have hcont : ContinuousOn γ (uIcc a b) := hγ.continuousOn
  have hderiv : IntervalIntegrable (fun t => deriv γ t) volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hne' : ∀ t ∈ uIcc a b, γ t - (s : ℂ) ≠ 0 := fun t ht => sub_ne_zero.mpr (h_ne t ht)
  have hindex : ∫ t in a..b, (γ t - (s : ℂ))⁻¹ * deriv γ t
      = 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b s := by
    rw [windingNumber_eq_integral_of_avoidance hcont h_ne
        (intervalIntegrable_inv_sub_mul_deriv hcont h_ne hderiv), ← mul_assoc,
      mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  have hterm : ∀ k : Fin (decomp.order s), IntervalIntegrable
      (fun t => decomp.coeff s k / (γ t - (s : ℂ)) ^ (k.val + 1) * deriv γ t) volume a b :=
    by
      intro k
      let F : ℝ → ℂ := fun t => decomp.coeff s k / (γ t - (s : ℂ)) ^ (k.val + 1)
      have hs : ContinuousOn (fun t : ℝ => γ t - (s : ℂ)) (uIcc a b) :=
        hcont.sub continuousOn_const
      have hp : ContinuousOn (fun t : ℝ => (γ t - (s : ℂ)) ^ (k.val + 1)) (uIcc a b) :=
        hs.pow _
      have hc : ContinuousOn (fun _ : ℝ => decomp.coeff s k) (uIcc a b) :=
        continuousOn_const
      have hF : ContinuousOn F (uIcc a b) :=
        hc.div hp (fun t ht => pow_ne_zero (k.val + 1) (hne' t ht))
      exact hderiv.continuousOn_mul hF
  have hsplit : ∫ t in a..b, deriv γ t • decomp.polarPart s (γ t)
      = ∑ k : Fin (decomp.order s),
          ∫ t in a..b, decomp.coeff s k / (γ t - (s : ℂ)) ^ (k.val + 1) * deriv γ t := by
    let F (k : Fin (decomp.order s)) (t : ℝ) :=
      decomp.coeff s k / (γ t - (s : ℂ)) ^ (k.val + 1) * deriv γ t
    have H := intervalIntegral.integral_finsetSum (s := Finset.univ) (f := F)
      (fun k _ => hterm k)
    refine (intervalIntegral.integral_congr (fun t _ => ?_)).trans H
    rw [smul_eq_mul, mul_comm, decomp.polarPart_eq s (γ t), Finset.sum_mul]
  have hval : ∀ k : Fin (decomp.order s),
      (∫ t in a..b, decomp.coeff s k / (γ t - (s : ℂ)) ^ (k.val + 1) * deriv γ t)
        = if k.val = 0 then
            decomp.coeff s k * (2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b s)
          else 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
    · rw [ite_eq_left hk0, ← hindex, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hk0]
      ring
    · rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hk_pos)]
      exact integral_pow_inv_mul_deriv_eq_zero (by omega) _ hγ hclosed h_ne
  rw [hsplit, Finset.sum_congr rfl fun k _ => hval k, decomp.sum_ite_coeff_eq_residue_mul s]
  ring

/-- The contour integral splits into the analytic remainder and the residue sum. -/
private theorem intervalIntegral_deriv_smul_eq_analyticRemainder_add_sum
    (decomp : PolarPartDecomposition f S U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, γ t ∉ (↑S : Set ℂ)) :
    ∫ t in a..b, deriv γ t • f (γ t)
      = (∫ t in a..b, deriv γ t • decomp.analyticRemainder (γ t))
        + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ a b s * residue f s := by
  classical
  have hcont : ContinuousOn γ (uIcc a b) := hγ.continuousOn
  have hderiv : IntervalIntegrable (fun t => deriv γ t) volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hne : ∀ s : S, ∀ t ∈ uIcc a b, γ t ≠ (s : ℂ) := fun s t ht h_eq =>
    hoff t ht (h_eq ▸ Finset.mem_coe.mpr s.2)
  have hpol_cont : ∀ s : S, ContinuousOn (fun t => decomp.polarPart s (γ t)) (uIcc a b) :=
    fun s => ContinuousOn.congr
      (continuousOn_finsetSum Finset.univ fun k _ => continuousOn_const.div
        ((hcont.sub continuousOn_const).pow (k.val + 1))
        fun t ht => pow_ne_zero _ (sub_ne_zero.mpr (hne s t ht)))
      fun t _ => decomp.polarPart_eq s (γ t)
  have hrem_int : IntervalIntegrable
      (fun t => deriv γ t • decomp.analyticRemainder (γ t)) volume a b :=
    hderiv.smul_continuousOn
      (decomp.analyticRemainder_differentiableOn.continuousOn.comp hcont hγU)
  have hpol_int : ∀ s ∈ S.attach, IntervalIntegrable
      (fun t => deriv γ t • decomp.polarPart s (γ t)) volume a b :=
    fun s _ => hderiv.smul_continuousOn (hpol_cont s)
  have hsum_int : IntervalIntegrable
      (fun t => ∑ s ∈ S.attach, deriv γ t • decomp.polarPart s (γ t)) volume a b := by
    have h := IntervalIntegrable.sum S.attach hpol_int
    rwa [Finset.sum_fn] at h
  have hf_eq : EqOn (fun t => deriv γ t • f (γ t))
      (fun t => deriv γ t • decomp.analyticRemainder (γ t)
        + ∑ s ∈ S.attach, deriv γ t • decomp.polarPart s (γ t)) (uIcc a b) := fun t ht => by
    simp only
    rw [decomp.f_eq (γ t) ⟨hγU t ht, hoff t ht⟩, smul_add, Finset.smul_sum]
  rw [intervalIntegral.integral_congr hf_eq, intervalIntegral.integral_add hrem_int hsum_int,
    intervalIntegral.integral_finsetSum hpol_int,
    Finset.sum_congr rfl fun s _ =>
      intervalIntegral_deriv_smul_polarPart decomp s hγ hclosed (hne s),
    Finset.mul_sum, ← Finset.sum_attach S
      fun s => 2 * (Real.pi : ℂ) * Complex.I * (windingNumber γ a b s * residue f s)]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => by ring)

/-- The residue theorem for an absolutely continuous loop null-homologous in an open set. -/
theorem integral_eq_sum_windingNumber_mul_residue
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f (U \ (↑S : Set ℂ)))
    (hmero : ∀ s ∈ S, MeromorphicAt f s) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hoff : ∀ t ∈ uIcc a b, γ t ∉ (↑S : Set ℂ))
    (hnull : IsNullHomologous γ a b U) :
    ∫ t in a..b, deriv γ t • f (γ t) =
       2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ a b s * residue f s := by
  let d := PolarPartDecomposition.ofMeromorphic hf hmero
  rw [intervalIntegral_deriv_smul_eq_analyticRemainder_add_sum d hγ hγU hclosed hoff,
    integral_eq_zero_of_nullHomologous hU d.analyticRemainder_differentiableOn hγ hγU hclosed hnull,
    zero_add]

/-! ## Closing a contour by a segment -/

/-- The straight segment from `γ b` back to `γ a`, parametrized by `[0,1]`. -/
@[expose]
def closingSegment (γ : ℝ → ℂ) (a b t : ℝ) : ℂ :=
  (1 - t) • γ b + t • γ a

/-- The curve on `[a,b+1]` formed by appending the return segment to `γ`. -/
@[expose]
def closeWithSegment (γ : ℝ → ℂ) (a b t : ℝ) : ℂ :=
  if t ≤ b then γ t else closingSegment γ a b (t - b)

/-- The closed curve agrees with the original curve on its initial interval. -/
theorem eqOn_closeWithSegment_left (γ : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    EqOn (closeWithSegment γ a b) γ (uIcc a b) := by
  intro t ht
  rw [uIcc_of_le hab] at ht
  simp [closeWithSegment, ht.2]

/-- The last unit interval of the closed curve traverses the return segment. -/
theorem eqOn_closeWithSegment_right (γ : ℝ → ℂ) (a b : ℝ) :
    EqOn (closeWithSegment γ a b) (fun u => closingSegment γ a b (u - b)) (uIcc b (b + 1)) := by
  intro t ht
  rw [uIcc_of_le (by linarith : b ≤ b + 1)] at ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    simp [closeWithSegment, closingSegment]
  · simp [closeWithSegment, not_le_of_gt h]

/-- The appended segment returns to the original starting point. -/
theorem closeWithSegment_eq_endpoints (γ : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    closeWithSegment γ a b a = closeWithSegment γ a b (b + 1) := by
  have h₁ := eqOn_closeWithSegment_left γ hab left_mem_uIcc
  have h₂ := eqOn_closeWithSegment_right γ a b right_mem_uIcc
  rw [h₁, h₂]
  simp [closingSegment]

private theorem contDiff_closingSegment (γ : ℝ → ℂ) (a b : ℝ) :
    ContDiff ℝ 1 (closingSegment γ a b) := by
  unfold closingSegment
  fun_prop

/-- Appending the return segment preserves absolute continuity. -/
theorem absolutelyContinuous_closeWithSegment {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (closeWithSegment γ a b) a (b + 1) := by
  have h : ContDiff ℝ 1 (fun t => closingSegment γ a b (t - b)) :=
    (contDiff_closingSegment γ a b).comp (contDiff_id.sub contDiff_const)
  exact AbsolutelyContinuousOnInterval.trans
    (hγ.congr fun t ht => (eqOn_closeWithSegment_left γ hab ht).symm)
    (h.contDiffOn.absolutelyContinuousOnInterval.congr
      fun t ht => (eqOn_closeWithSegment_right γ a b ht).symm)

/-- Winding adds over adjacent absolutely continuous pieces avoiding the base point. -/
theorem windingNumber_concat_absolutelyContinuous
    {γ : ℝ → ℂ} {a b c : ℝ} {z : ℂ}
    (h₁ : AbsolutelyContinuousOnInterval γ a b)
    (h₂ : AbsolutelyContinuousOnInterval γ b c)
    (hz₁ : z ∉ γ '' uIcc a b) (hz₂ : z ∉ γ '' uIcc b c) :
    windingNumber γ a c z = windingNumber γ a b z + windingNumber γ b c z := by
  apply windingNumber_concat
  · exact cauchyPVExistsAt_of_avoidance h₁.continuousOn
      (fun t ht he => hz₁ ⟨t, ht, he⟩) (h₁.intervalIntegrable_inv_sub_mul_deriv hz₁)
  · exact cauchyPVExistsAt_of_avoidance h₂.continuousOn
      (fun t ht he => hz₂ ⟨t, ht, he⟩) (h₂.intervalIntegrable_inv_sub_mul_deriv hz₂)

/-- The winding of the closed curve adds the winding of the return segment. -/
theorem windingNumber_closeWithSegment_eq_add {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hz : z ∉ closeWithSegment γ a b '' uIcc a (b + 1)) :
    windingNumber (closeWithSegment γ a b) a (b + 1) z =
      windingNumber γ a b z + windingNumber (closingSegment γ a b) 0 1 z := by
  have h₁ := eqOn_closeWithSegment_left γ hab
  have h₂ := eqOn_closeWithSegment_right γ a b
  have hshift : ContDiff ℝ 1 (fun t : ℝ => t - b) := contDiff_id.sub contDiff_const
  have hclose := contDiff_closingSegment γ a b
  have h01 : AbsolutelyContinuousOnInterval (closingSegment γ a b) 0 1 :=
    hclose.contDiffOn.absolutelyContinuousOnInterval
  have h₂ac : AbsolutelyContinuousOnInterval (fun t => closingSegment γ a b (t - b)) b (b + 1) :=
    (hclose.comp hshift).contDiffOn.absolutelyContinuousOnInterval
  have hz₁ : z ∉ closeWithSegment γ a b '' uIcc a b := by
    refine fun hm => hz (image_mono ?_ hm)
    rw [uIcc_of_le hab, uIcc_of_le (by linarith : a ≤ b + 1)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hz₂ : z ∉ closeWithSegment γ a b '' uIcc b (b + 1) := by
    refine fun hm => hz (image_mono ?_ hm)
    rw [uIcc_of_le (by linarith : b ≤ b + 1), uIcc_of_le (by linarith : a ≤ b + 1)]
    exact Icc_subset_Icc hab le_rfl
  have hz₃ : z ∉ closingSegment γ a b '' uIcc 0 1 := by
    rintro ⟨u, hu, he⟩
    rw [uIcc_of_le zero_le_one] at hu
    have ht : b + u ∈ uIcc b (b + 1) := by
      rw [uIcc_of_le (by linarith : b ≤ b + 1)]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    apply hz₂
    exact ⟨_, ht, by simpa only [h₂ ht, add_sub_cancel_left] using he⟩
  have hac₁ : AbsolutelyContinuousOnInterval (closeWithSegment γ a b) a b := hγ.congr h₁.symm
  have hac₂ : AbsolutelyContinuousOnInterval (closeWithSegment γ a b) b (b + 1) :=
    h₂ac.congr h₂.symm
  have hcomp : windingNumber (fun t => closingSegment γ a b (t - b)) b (b + 1) z =
      windingNumber (closingSegment γ a b) 0 1 z :=
    h01.windingNumber_comp_of_monotoneOn (θ := fun t => t - b)
      (a := b) (b := b + 1) hshift.contDiffOn.absolutelyContinuousOnInterval
      (by linarith) (fun x _ y _ h => sub_le_sub_right h b) (sub_self _) (by ring) hz₃
  have H := windingNumber_concat_absolutelyContinuous hac₁ hac₂ hz₁ hz₂
  rw [H]
  exact congrArg₂ (· + ·) (windingNumber_congr_curve (h₁.mono uIoo_subset_uIcc_self))
    ((windingNumber_congr_curve (h₂.mono uIoo_subset_uIcc_self)).trans hcomp)

private theorem hasDerivAt_closingSegment (γ : ℝ → ℂ) (a b t : ℝ) :
    HasDerivAt (closingSegment γ a b) (γ a - γ b) t := by
  have h₁ := ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const (γ b)
  have h₂ := (hasDerivAt_id t).smul_const (γ a)
  have h : HasDerivAt (fun u : ℝ => (1 - u) • γ b + u • γ a)
      ((-1 : ℝ) • γ b + (1 : ℝ) • γ a) t :=
    h₁.add h₂
  unfold closingSegment
  simpa only [one_smul, neg_smul, neg_add_eq_sub] using h

/-- Integrating over the closed curve adds the integral over the return segment. -/
theorem integral_closeWithSegment_eq_add {γ : ℝ → ℂ} {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hf₁ : ContinuousOn (fun t => f (γ t)) (uIcc a b))
    (hf₂ : ContinuousOn (fun t => f (closingSegment γ a b t)) (uIcc 0 1)) :
    ∫ t in a..b + 1, deriv (closeWithSegment γ a b) t • f (closeWithSegment γ a b t) =
      (∫ t in a..b, deriv γ t • f (γ t)) +
        (γ a - γ b) • ∫ t in 0..1, f (closingSegment γ a b t) := by
  have h₁ := eqOn_closeWithSegment_left γ hab
  have h₂ := eqOn_closeWithSegment_right γ a b
  have hshift : ContDiff ℝ 1 (fun t : ℝ => t - b) := contDiff_id.sub contDiff_const
  let δ : ℝ → ℂ := fun t => closingSegment γ a b (t - b)
  have hδ : ContDiff ℝ 1 δ := (contDiff_closingSegment γ a b).comp hshift
  have hδAC : AbsolutelyContinuousOnInterval δ b (b + 1) :=
    hδ.contDiffOn.absolutelyContinuousOnInterval
  have hδCont : ContinuousOn (fun t => f (δ t)) (uIcc b (b + 1)) :=
    hf₂.comp hshift.continuous.continuousOn (by
      intro t ht
      rw [uIcc_of_le (by linarith : b ≤ b + 1)] at ht
      rw [uIcc_of_le zero_le_one]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hI₁ := hγ.intervalIntegrable_deriv_of_finiteDimensional.smul_continuousOn hf₁
  have hI₂ := hδAC.intervalIntegrable_deriv_of_finiteDimensional.smul_continuousOn hδCont
  rw [intervalIntegral_deriv_smul_eq_add_of_eqOn
    (h₁.mono uIoo_subset_uIcc_self) (h₂.mono uIoo_subset_uIcc_self) hI₁ hI₂]
  congr 1
  have hderiv (t : ℝ) : deriv δ t = γ a - γ b := by
    have hd := (hasDerivAt_closingSegment γ a b (t - b)).scomp t
      ((hasDerivAt_id t).sub_const b)
    simpa only [δ, Function.comp_def, id_eq, one_smul] using hd.deriv
  simp only [hderiv, δ, intervalIntegral.integral_smul]
  rw [intervalIntegral.integral_comp_sub_right (fun t => f (closingSegment γ a b t)) b]
  simp

/-- A contour absolutely continuous on every compact interval is continuous. -/
theorem continuous_of_locally_absolutelyContinuous {L : ℝ → ℂ}
    (hAC : ∀ T > 0, AbsolutelyContinuousOnInterval L (-T) T) : Continuous L :=
  continuous_iff_continuousAt.mpr fun t => by
    let T := |t| + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have ht : t ∈ Ioo (-T) T := by
      exact ⟨by dsimp [T]; linarith [neg_abs_le t], by dsimp [T]; linarith [le_abs_self t]⟩
    have ht' : Icc (-T) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hc := (hAC T hT).continuousOn
    rw [uIcc_of_le (by linarith)] at hc
    exact (hc t ⟨ht.1.le, ht.2.le⟩).continuousAt ht'

/-- Absolute continuity controls the compact contribution to an integral with integrable tails. -/
theorem integrable_deriv_mul_comp_of_tail_bounds {L : ℝ → ℂ} {f : ℂ → ℂ}
    (hAC : ∀ T > 0, AbsolutelyContinuousOnInterval L (-T) T)
    (hf : Continuous (fun t => f (L t))) {gp gm : ℝ → ℝ}
    (hgp : Integrable gp) (hgm : Integrable gm)
    (hp : ∀ᶠ t in atTop, ‖deriv L t * f (L t)‖ ≤ gp t)
    (hm : ∀ᶠ t in atBot, ‖deriv L t * f (L t)‖ ≤ gm t) :
    Integrable (fun t => deriv L t * f (L t)) := by
  have hloc (R : ℝ) (hR : 0 ≤ R) :
      IntegrableOn (fun t => deriv L t * f (L t)) (Icc (-R) R) := by
    have hSub : uIcc (-R) R ⊆ uIcc (-(R + 1)) (R + 1) := by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) (by linarith)
    have hA := (hAC (R + 1) (by linarith)).mono hSub
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -R ≤ R)).mp
    simpa only [smul_eq_mul] using
      hA.intervalIntegrable_deriv_of_finiteDimensional.smul_continuousOn hf.continuousOn
  have hmeas : Measurable (deriv L) := measurable_deriv L
  exact integrable_of_integrableOn_Icc_of_eventually_norm_le
    (hmeas.aestronglyMeasurable.mul hf.aestronglyMeasurable) hloc hgp hgm hp hm

end Complex.AbsolutelyContinuousContour
