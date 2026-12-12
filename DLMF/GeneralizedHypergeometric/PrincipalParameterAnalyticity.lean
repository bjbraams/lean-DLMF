/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.PathContinuation
import DLMF.GeneralizedHypergeometric.ParameterSeries
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties

/-!
# Parameter analyticity of the principal generalized hypergeometric function

The principal cut-plane branch agrees with continuation along nonsingular radial paths.
At each positive real point above one its upper-side value agrees with the endpoint
of a path arriving through the upper half-plane.
-/

public noncomputable section

open Complex Filter Metric Set
open scoped Topology ComplexOrder

namespace DLMF.Hypergeometric

/-- The pair of ordered upper and lower parameter vectors. -/
private abbrev ParameterVector (p q : ℕ) := (Fin p → ℂ) × (Fin q → ℂ)

/-- Regularization gives differentiability in the parameter vectors. -/
private theorem differentiable_regularizedHGFun_parameters {p q : ℕ} (h : p ≤ q + 1)
    (z : ℂ) (hz : p = q + 1 → ‖z‖ < 1) :
    Differentiable ℂ (fun P : ParameterVector p q =>
      regularizedHGFun (parametersOfFin P.1) (parametersOfFin P.2) z) := by
  intro P
  have hc : AnalyticAt ℂ (fun Q : ParameterVector p q => (Q, z)) P := by fun_prop
  exact ((analyticAt_regularizedHGFun_joint h (P, z) hz).comp
    (f := fun Q : ParameterVector p q => (Q, z)) hc).differentiableAt

/-- The principal branch locally agrees with the defining series in the unit disk. -/
private theorem eventuallyEq_principal_series_on_disk (a b : Multiset ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGeneralizedHypergeometric a b =ᶠ[𝓝 z] regularizedHGFun a b := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  exact regularizedGeneralizedHypergeometric_eq_series (mem_ball_zero_iff.mp hw)

/-- The principal branch is differentiable in the parameters on the cut plane. -/
private theorem differentiable_principal_parameters_on_cutPlane (q : ℕ) {z : ℂ}
    (hz : z ∈ cutPlane) (hz₀ : z ≠ 0) :
    Differentiable ℂ (fun P : ParameterVector (q + 1) q =>
      regularizedGeneralizedHypergeometric (parametersOfFin P.1) (parametersOfFin P.2) z) := by
  let r := (‖z‖ + 1)⁻¹
  have hr₀ : 0 < r := by dsimp only [r]; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg z])
  let α (t : ℝ) := r + (1 - r) * t
  let γ (t : ℝ) := (α t : ℂ) * z
  have hc : ContinuousOn γ (Icc 0 1) := by dsimp only [γ, α]; fun_prop
  have hα (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < α t ∧ α t ≤ 1 := by
    dsimp only [α]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr₁) ht.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr₁) (sub_nonneg.mpr ht.2)]
  have hcut (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ cutPlane := by
    simpa only [γ, mul_comm] using mul_ofReal_mem_cutPlane hz ⟨(hα t ht).1.le, (hα t ht).2⟩
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ≠ 0 ∧ γ t ≠ 1 := by
    refine ⟨mul_ne_zero (ofReal_ne_zero.mpr (hα t ht).1.ne') hz₀, ?_⟩
    intro he
    have hcut' := hcut t ht
    rw [he] at hcut'
    exact (one_sub_ne_zero_of_mem_cutPlane hcut') (sub_self _)
  have h₀ : ‖γ 0‖ < 1 := by
    simp only [γ, α, mul_zero, add_zero, norm_mul, norm_real, Real.norm_of_nonneg hr₀.le, r,
      inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have h₁ : γ 1 = z := by
    simp only [γ, α, mul_one, add_sub_cancel, ofReal_one, one_mul]
  let F (P : ParameterVector (q + 1) q) (_ : ℝ) :=
    regularizedGeneralizedHypergeometric (parametersOfFin P.1) (parametersOfFin P.2)
  have hF (P : ParameterVector (q + 1) q) :
      TauCeti.IsAnalyticContinuationAlong (F P) γ (Icc 0 1) ∧
        F P 0 =ᶠ[𝓝 (γ 0)] regularizedHGFun (parametersOfFin P.1) (parametersOfFin P.2) := by
    refine ⟨TauCeti.IsAnalyticContinuationAlong.const hc ?_, eventuallyEq_principal_series_on_disk
      _ _ h₀⟩
    exact fun t ht => analyticOnNhd_regularizedGeneralizedHypergeometric
      (by simp [parametersOfFin]) _ (hcut t ht)
  simpa only [F, h₁] using differentiable_generalizedContinued_parameter γ hc hs h₀ F hF

/-- The upper boundary branch retains differentiability in the parameters. -/
private theorem differentiable_principal_parameters_upper_side (q : ℕ) {x : ℝ} (hx : 1 < x) :
    Differentiable ℂ (fun P : ParameterVector (q + 1) q =>
      regularizedGeneralizedHypergeometric (parametersOfFin P.1) (parametersOfFin P.2) x) := by
  classical
  let γ (t : ℝ) : ℂ := ((t * x : ℝ) : ℂ) + (((1 - t) / 2 : ℝ) : ℂ) * I
  have hc : Continuous γ := by dsimp only [γ]; fun_prop
  have h₁ : γ 1 = x := by simp [γ]
  have him (t : ℝ) : (γ t).im = (1 - t) / 2 := by simp [γ, mul_im]
  have hpos (t : ℝ) (ht : t < 1) : 0 < (γ t).im := by rw [him]; linarith
  have h₀ : ‖γ 0‖ < 1 := by
    simp only [γ, zero_mul, ofReal_zero, sub_zero, zero_add, norm_mul, norm_real, norm_I,
      mul_one]
    norm_num
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ≠ 0 ∧ γ t ≠ 1 := by
    rcases lt_or_eq_of_le ht.2 with ht' | rfl
    · have hpos := hpos t ht'
      constructor
      · intro he
        rw [he, zero_im] at hpos
        exact (lt_irrefl _ hpos)
      · intro he
        rw [he, one_im] at hpos
        exact (lt_irrefl _ hpos)
    · rw [h₁]
      exact ⟨ofReal_ne_zero.mpr (by linarith), fun he => by
        have hreal := congrArg Complex.re he
        simp only [ofReal_re, one_re] at hreal
        linarith⟩
  have hex (P : ParameterVector (q + 1) q) :
      ∃ F : ℝ → ℂ → ℂ, TauCeti.IsAnalyticContinuationAlong F γ (Icc 0 1) ∧
        F 0 =ᶠ[𝓝 (γ 0)] regularizedHGFun (parametersOfFin P.1) (parametersOfFin P.2) :=
    generalizedHypergeometric_continuation_along (by simp [parametersOfFin])
      γ hc.continuousOn hs h₀
  let F (P : ParameterVector (q + 1) q) := (hex P).choose
  have hF (P : ParameterVector (q + 1) q) := (hex P).choose_spec
  have hd := differentiable_generalizedContinued_parameter γ hc.continuousOn hs h₀ F hF
  let L : Filter ℝ := 𝓝[<] (1 : ℝ)
  have hIco : ∀ᶠ t : ℝ in L, t ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),
      (show Set.Iio (1 : ℝ) ∈ L from self_mem_nhdsWithin)] with t ht ht'
    exact ⟨ht.le, ht'⟩
  have hLIcc : L ≤ 𝓝[Icc (0 : ℝ) 1] 1 := by
    rw [nhdsWithin]
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hIco.mono fun _ ht => ⟨ht.1, ht.2.le⟩))
  have hpath : Tendsto γ L (𝓝 (γ 1)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpathUpper : Tendsto γ L (𝓝[{w : ℂ | 0 < w.im}] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [h₁] using hpath, hIco.mono fun t ht => hpos t ht.2⟩
  have he (P : ParameterVector (q + 1) q) :
      F P 1 (γ 1) = regularizedGeneralizedHypergeometric (parametersOfFin P.1)
        (parametersOfFin P.2) x := by
    let a := parametersOfFin P.1
    let b := parametersOfFin P.2
    let G := regularizedGeneralizedHypergeometric a b
    change F P 1 (γ 1) = G x
    have hcard : a.card = b.card + 1 := by simp [a, b, parametersOfFin]
    have hGa : AnalyticOnNhd ℂ G cutPlane :=
      analyticOnNhd_regularizedGeneralizedHypergeometric hcard
    have h₀eq : F P 0 =ᶠ[𝓝 (γ 0)] G :=
      (hF P).2.trans (eventuallyEq_principal_series_on_disk a b h₀).symm
    have hvalue (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : F P t (γ t) = G (γ t) := by
      have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2.le
      have ht₀ : 0 ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht.1⟩
      have htt : t ∈ Icc (0 : ℝ) t := ⟨ht.1, le_rfl⟩
      exact (((hF P).1.mono hsub).eventuallyEq_of_mapsTo (convex_Icc 0 t).isPreconnected
        isOpen_cutPlane hGa.differentiableOn
        (fun u hu => mem_cutPlane_of_im_pos (hpos u (hu.2.trans_lt ht.2)))
        ht₀ htt h₀eq).eq_of_nhds
    have ht₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hFlim : Tendsto (fun t => F P t (γ t)) L (𝓝 (F P 1 (γ 1))) := by
      apply (((hF P).1.analyticAt 1 ht₁).continuousAt.tendsto.comp hpath).congr'
      exact (((hF P).1.locallyEq 1 ht₁).filter_mono hLIcc).mono fun _ ht => ht.eq_of_nhds.symm
    have hGupper : Tendsto G (𝓝[{w : ℂ | 0 < w.im}] (x : ℂ)) (𝓝 (G x)) := by
      have hchoice := principalContinuation_exists a b hcard
      have heq : G = (Classical.choice hchoice).value :=
        funext (regularizedGeneralizedHypergeometric_eq_choice hcard hchoice)
      rw [heq]
      exact (Classical.choice hchoice).upper_boundary x hx
    exact tendsto_nhds_unique hFlim
      ((hGupper.comp hpathUpper).congr' (hIco.mono fun t ht => (hvalue t ht).symm))
  rw [show (fun P => F P 1 (γ 1)) = _ from funext he] at hd
  exact hd

/-- The regularized principal branch is jointly entire in all parameters at every nonsingular fixed
argument. -/
@[dlmf 16.2.E5]
theorem differentiable_regularizedGeneralizedHypergeometric_parameter {p q : ℕ} (h : p ≤ q + 1) {z :
    ℂ}
    (hz : p = q + 1 → z ≠ 1) :
    Differentiable ℂ (fun P : (Fin p → ℂ) × (Fin q → ℂ) =>
      regularizedGeneralizedHypergeometric (parametersOfFin P.1) (parametersOfFin P.2) z) := by
  by_cases hp : p = q + 1
  · subst p
    have hz₁ := hz rfl
    by_cases hz₀ : z = 0
    · subst z
      simp_rw [regularizedGeneralizedHypergeometric_eq_series (by simp : ‖(0 : ℂ)‖ < 1)]
      exact differentiable_regularizedHGFun_parameters h 0 (by simp)
    by_cases hcut : z ∈ cutPlane
    · exact differentiable_principal_parameters_on_cutPlane q hcut hz₀
    · have hle : 1 - z ≤ 0 := by
        simpa only [mem_cutPlane, mem_slitPlane_iff_not_le_zero, not_not] using hcut
      have hre : 1 ≤ z.re := by
        have he := (Complex.le_def.mp hle).1
        simp only [sub_re, one_re, zero_re] at he
        linarith
      have him : z.im = 0 := by
        have he := (Complex.le_def.mp hle).2
        simp only [sub_im, one_im, zero_im, zero_sub, neg_eq_zero] at he
        exact he
      have hzre : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
      have hgt : 1 < z.re := by
        refine lt_of_le_of_ne hre fun he => hz₁ ?_
        rw [hzre, ← he, ofReal_one]
      rw [hzre]
      exact differentiable_principal_parameters_upper_side q hgt
  · have he (P : ParameterVector p q) :
      (parametersOfFin P.1).card ≠ (parametersOfFin P.2).card + 1 := by
      simpa only [parametersOfFin, Multiset.coe_card, List.length_ofFn] using hp
    simp_rw [regularizedGeneralizedHypergeometric_of_card_ne (he _)]
    exact differentiable_regularizedHGFun_parameters h z (fun h => False.elim (hp h))

end DLMF.Hypergeometric
