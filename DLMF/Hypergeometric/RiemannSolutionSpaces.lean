/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Riemann
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Linear equivalences of Riemann solution spaces

The maps are actual complex-linear maps on function spaces, whose restrictions
are bijections between the indicated solution sets. Zero extension outside the
open domains removes irrelevant arbitrary values and makes injectivity meaningful.
The Gauss equivalence uses the operator identity for the cross-ratio and exponent
gauge, along with Mathlib's congruence of derivatives on a neighborhood.
Source: Kristensson, *Second Order Differential Equations*, Chapter 4,
§§4.1–4.4, pp. 45–60; Chapter 5, §5.1, pp. 63–69; DLMF §15.11.

## Main results

* `exists_linearMap_bijOn_riemannSolutions_mobius`: Möbius pullback gives a complex-linear bijection
  of Riemann solution spaces on any open domain avoiding the marked points and the coordinate pole
* `exists_linearMap_bijOn_riemannNormalSolutions_gauge`: The normalized exponent gauge is a
  complex-linear bijection, with inverse obtained by negating both gauge exponents
* `exists_linearMap_bijOn_riemannSolutions_gauss`: Every finite-three-singularity Riemann equation
  is linearly equivalent to the Gauss equation after the explicit cross-ratio and exponent gauge
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace DLMF.Hypergeometric

/-- Evaluating the Papperitz operator uses only the germ of the function. -/
private theorem riemannOperator_congr_germ (α β γ a₁ a₂ b₁ b₂ c₁ c₂ : ℂ)
    {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    riemannOperator α β γ a₁ a₂ b₁ b₂ c₁ c₂ f z =
      riemannOperator α β γ a₁ a₂ b₁ b₂ c₁ c₂ g z := by
  simp only [riemannOperator, h.iteratedDeriv_eq 2, h.deriv_eq, h.eq_of_nhds]

/-- Möbius covariance for a nonzero determinant follows by rescaling the matrix
to determinant one. -/
private theorem riemannOperator_mobius_eq_zero {α β γ a₁ a₂ b₁ b₂ c₁ c₂ κ l μ ν z : ℂ}
    {f : ℂ → ℂ} (hdet : κ * ν - l * μ ≠ 0)
    (hfuchs : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα : μ * α + ν ≠ 0) (hβ : μ * β + ν ≠ 0) (hγ : μ * γ + ν ≠ 0)
    (hz : μ * z + ν ≠ 0) (hzα : z ≠ α) (hzβ : z ≠ β) (hzγ : z ≠ γ)
    (hf : ContDiffAt ℂ 2 f ((κ * z + l) / (μ * z + ν)))
    (heq : riemannOperator ((κ * α + l) / (μ * α + ν)) ((κ * β + l) / (μ * β + ν))
      ((κ * γ + l) / (μ * γ + ν)) a₁ a₂ b₁ b₂ c₁ c₂ f ((κ * z + l) / (μ * z + ν)) = 0) :
    riemannOperator α β γ a₁ a₂ b₁ b₂ c₁ c₂
      (fun w => f ((κ * w + l) / (μ * w + ν))) z = 0 := by
  let Δ := κ * ν - l * μ
  let r := Δ ^ (1 / 2 : ℂ)
  let η := r⁻¹
  have hr : r ≠ 0 := fun h => hdet ((cpow_eq_zero_iff _ _).mp h).1
  have hη : η ≠ 0 := inv_ne_zero hr
  have hrsq : r ^ 2 = Δ := by
    dsimp only [r]
    rw [pow_two, ← cpow_add _ _ hdet, add_halves, cpow_one]
  have hdet' : (η * κ) * (η * ν) - (η * l) * (η * μ) = 1 := by
    rw [show (η * κ) * (η * ν) - (η * l) * (η * μ) = η ^ 2 * Δ by dsimp only [Δ]; ring]
    dsimp only [η]
    rw [inv_pow, hrsq, inv_mul_cancel₀ hdet]
  have hden (w : ℂ) (hw : μ * w + ν ≠ 0) : (η * μ) * w + η * ν ≠ 0 := by
    rw [show (η * μ) * w + η * ν = η * (μ * w + ν) by ring]
    exact mul_ne_zero hη hw
  have hnorm (w : ℂ) :
      ((η * κ) * w + η * l) / ((η * μ) * w + η * ν) = (κ * w + l) / (μ * w + ν) := by
    rw [show (η * κ) * w + η * l = η * (κ * w + l) by ring,
      show (η * μ) * w + η * ν = η * (μ * w + ν) by ring,
      mul_div_mul_left _ _ hη]
  have he := riemann_mobius_covariance hdet' hfuchs hαβ hαγ hβγ
    (hden α hα) (hden β hβ) (hden γ hγ) (hden z hz) hzα hzβ hzγ
    (by simpa only [hnorm] using hf) (by simpa only [hnorm] using heq)
  simpa only [hnorm] using he

/-- Möbius pullback gives a complex-linear bijection of Riemann solution spaces
on any open domain avoiding the marked points and the coordinate pole. The image
domain is explicit. Zero extension excludes irrelevant values outside either domain.
Kristensson, Chapter 4, Theorem 4.1, pp. 52–55; DLMF 15.11.5–15.11.6. -/
theorem exists_linearMap_bijOn_riemannSolutions_mobius
    (α β γ a₁ a₂ b₁ b₂ c₁ c₂ κ l μ ν : ℂ)
    (hdet : κ * ν - l * μ ≠ 0) (hfuchs : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα : μ * α + ν ≠ 0) (hβ : μ * β + ν ≠ 0) (hγ : μ * γ + ν ≠ 0)
    {U : Set ℂ} (hU : IsOpen U)
    (hregular : ∀ z ∈ U, μ * z + ν ≠ 0 ∧ z ≠ α ∧ z ≠ β ∧ z ≠ γ) :
    let T := fun z : ℂ => (κ * z + l) / (μ * z + ν)
    let V := T '' U
    ∃ L : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ),
      (∀ f z, L f z = U.indicator (fun w => f (T w)) z) ∧
      BijOn L
        (riemannSolutions (T α) (T β) (T γ) a₁ a₂ b₁ b₂ c₁ c₂ V ∩
          {f | ∀ z, z ∉ V → f z = 0})
        (riemannSolutions α β γ a₁ a₂ b₁ b₂ c₁ c₂ U ∩
          {f | ∀ z, z ∉ U → f z = 0}) := by
  let T (z : ℂ) := (κ * z + l) / (μ * z + ν)
  let S (w : ℂ) := (ν * w + -l) / (-μ * w + κ)
  let V := T '' U
  have hden (z : ℂ) (hz : μ * z + ν ≠ 0) :
      -μ * T z + κ = (κ * ν - l * μ) / (μ * z + ν) := by
    dsimp only [T]
    field_simp
    ring
  have hden' (w : ℂ) (hw : -μ * w + κ ≠ 0) :
      μ * S w + ν = (κ * ν - l * μ) / (-μ * w + κ) := by
    dsimp only [S]
    generalize hd : -μ * w + κ = d at hw ⊢
    field_simp
    rw [← hd]
    ring
  have hSreg (z : ℂ) (hz : μ * z + ν ≠ 0) : -μ * T z + κ ≠ 0 := by
    rw [hden z hz]
    exact div_ne_zero hdet hz
  have hST (z : ℂ) (hz : μ * z + ν ≠ 0) : S (T z) = z := by
    apply (div_eq_iff (hSreg z hz)).mpr
    dsimp only [T]
    generalize hd : μ * z + ν = d at hz ⊢
    field_simp
    rw [← hd]
    ring
  have hTS (w : ℂ) (hw : -μ * w + κ ≠ 0) : T (S w) = w := by
    have hw' : μ * S w + ν ≠ 0 := by rw [hden' w hw]; exact div_ne_zero hdet hw
    apply (div_eq_iff hw').mpr
    dsimp only [S]
    generalize hd : -μ * w + κ = d at hw ⊢
    field_simp
    rw [← hd]
    ring
  have hTinj (z w : ℂ) (hz : μ * z + ν ≠ 0) (hw : μ * w + ν ≠ 0)
      (he : T z = T w) : z = w :=
    (hST z hz).symm.trans ((congrArg S he).trans (hST w hw))
  have hVβ (w : ℂ) (hw : w ∈ V) : -μ * w + κ ≠ 0 ∧ S w ∈ U := by
    rcases hw with ⟨z, hz, rfl⟩
    exact ⟨hSreg z (hregular z hz).1, by rwa [hST z (hregular z hz).1]⟩
  have hVo : IsOpen V := by
    have he : V = {w | -μ * w + κ ≠ 0} ∩ S ⁻¹' U := by
      ext w
      refine Iff.intro (hVβ w) ?_
      rintro ⟨hn, hu⟩
      exact ⟨S w, hu, hTS w hn⟩
    have hC : ContinuousOn S {w | -μ * w + κ ≠ 0} := by
      intro z hz
      have hn : -μ * z + κ ≠ 0 := hz
      exact (show ContinuousAt S z by dsimp only [S]; fun_prop).continuousWithinAt
    rw [he]
    exact hC.isOpen_inter_preimage (isOpen_ne_fun (by fun_prop) continuous_const) hU
  have hdT : ContDiffOn ℂ 2 T U := by
    intro z hz
    have h := (hregular z hz).1
    exact (show ContDiffAt ℂ 2 T z by dsimp only [T]; fun_prop).contDiffWithinAt
  have hdS : ContDiffOn ℂ 2 S V := by
    intro w hw
    have h := (hVβ w hw).1
    exact (show ContDiffAt ℂ 2 S w by dsimp only [S]; fun_prop).contDiffWithinAt
  have hTmap : MapsTo T U V := fun z hz => ⟨z, hz, rfl⟩
  have hSmap : MapsTo S V U := fun w hw => (hVβ w hw).2
  let L : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun f => U.indicator (f ∘ T)
      map_add' := fun f g => by
        funext z
        by_cases hz : z ∈ U <;> simp [hz, Function.comp_def]
      map_smul' := fun c f => by
        funext z
        by_cases hz : z ∈ U <;> simp [hz, Function.comp_def] }
  have hL (f : ℂ → ℂ) (z : ℂ) : L f z = U.indicator (f ∘ T) z := rfl
  refine ⟨L, fun f z => rfl, ?_, ?_, ?_⟩
  · rintro f ⟨⟨hf, hfe⟩, _⟩
    refine ⟨⟨(hf.comp hdT hTmap).congr (fun z hz => indicator_of_mem hz _), ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨hzd, hzα, hzβ, hzγ⟩ := hregular z hz
      have hg : L f =ᶠ[𝓝 z] f ∘ T := by
        filter_upwards [hU.mem_nhds hz] with w hw
        rw [hL, indicator_of_mem hw]
      rw [riemannOperator_congr_germ _ _ _ _ _ _ _ _ _ hg]
      exact riemannOperator_mobius_eq_zero hdet hfuchs hαβ hαγ hβγ hα hβ hγ hzd hzα hzβ hzγ
        ((hf (T z) (hTmap hz)).contDiffAt (hVo.mem_nhds (hTmap hz))) (hfe (T z) (hTmap hz))
    · intro z hz
      exact indicator_of_notMem hz _
  · rintro f ⟨_, hf⟩ g ⟨_, hg⟩ he
    funext w
    by_cases hw : w ∈ V
    · simpa only [hL, indicator_of_mem (hSmap hw), Function.comp_apply,
        hTS w (hVβ w hw).1] using congrFun he (S w)
    · rw [hf w hw, hg w hw]
  · rintro g ⟨⟨hg, hge⟩, hg0⟩
    let f := V.indicator (g ∘ S)
    have hfd : ContDiffOn ℂ 2 f V :=
      (hg.comp hdS hSmap).congr (fun w hw => indicator_of_mem hw _)
    refine ⟨f, ⟨⟨hfd, ?_⟩, fun w hw => indicator_of_notMem hw _⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hw : T z ∈ V := hTmap hz
      obtain ⟨hzd, hzα, hzβ, hzγ⟩ := hregular z hz
      have hgerm : f =ᶠ[𝓝 (T z)] g ∘ S := by
        filter_upwards [hVo.mem_nhds hw] with w hw using indicator_of_mem hw _
      rw [riemannOperator_congr_germ _ _ _ _ _ _ _ _ _ hgerm]
      have hdet' : ν * κ - (-l) * (-μ) ≠ 0 := by
        rwa [show ν * κ - (-l) * (-μ) = κ * ν - l * μ by ring]
      have hgA : ContDiffAt ℂ 2 g (S (T z)) :=
        (hg _ (hSmap hw)).contDiffAt (hU.mem_nhds (hSmap hw))
      have hgE : riemannOperator (S (T α)) (S (T β)) (S (T γ))
          a₁ a₂ b₁ b₂ c₁ c₂ g (S (T z)) = 0 := by
        rw [hST α hα, hST β hβ, hST γ hγ, hST z hzd]
        exact hge z hz
      exact riemannOperator_mobius_eq_zero hdet' hfuchs
        (fun h => hαβ (hTinj _ _ hα hβ h)) (fun h => hαγ (hTinj _ _ hα hγ h))
        (fun h => hβγ (hTinj _ _ hβ hγ h))
        (hSreg _ hα) (hSreg _ hβ) (hSreg _ hγ) (hSreg _ hzd)
        (fun h => hzα (hTinj _ _ hzd hα h)) (fun h => hzβ (hTinj _ _ hzd hβ h))
        (fun h => hzγ (hTinj _ _ hzd hγ h)) hgA hgE
    · funext z
      by_cases hz : z ∈ U
      · simp only [hL, f, indicator_of_mem hz, Function.comp_apply,
          indicator_of_mem (hTmap hz), hST z (hregular z hz).1]
      · rw [hL, indicator_of_notMem hz, hg0 z hz]

/-- The normalized exponent gauge is a complex-linear bijection, with inverse
obtained by negating both gauge exponents. Principal powers are analytic and
nonzero on the indicated branch domain. Kristensson, Chapter 4, §4.3.1, (4.3),
pp. 49–50; DLMF 15.11.8. -/
theorem exists_linearMap_bijOn_riemannNormalSolutions_gauge
    (a₁ a₂ b₁ b₂ c₁ c₂ l m : ℂ)
    (hfuchs : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1)
    {U : Set ℂ} (hU : IsOpen U)
    (hbranch : ∀ z ∈ U, z ∈ slitPlane ∧ 1 - z ∈ slitPlane) :
    ∃ L : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ),
      (∀ f z, L f z = U.indicator (fun w => w ^ l * (1 - w) ^ m * f w) z) ∧
      BijOn L
        {f | ContDiffOn ℂ 2 f U ∧
          (∀ z ∈ U, riemannNormalOperator a₁ a₂ b₁ b₂ c₁ c₂ f z = 0) ∧
          ∀ z, z ∉ U → f z = 0}
        {f | ContDiffOn ℂ 2 f U ∧
          (∀ z ∈ U, riemannNormalOperator (a₁ + l) (a₂ + l) (b₁ + m) (b₂ + m)
            (c₁ - l - m) (c₂ - l - m) f z = 0) ∧ ∀ z, z ∉ U → f z = 0} := by
  let W (p q z : ℂ) := z ^ p * (1 - z) ^ q
  let F (p q : ℂ) (f : ℂ → ℂ) := U.indicator (fun z => W p q z * f z)
  let Sol (a₁ a₂ b₁ b₂ c₁ c₂ : ℂ) (f : ℂ → ℂ) :=
    ContDiffOn ℂ 2 f U ∧ (∀ z ∈ U, riemannNormalOperator a₁ a₂ b₁ b₂ c₁ c₂ f z = 0) ∧
      ∀ z, z ∉ U → f z = 0
  have hW (p q : ℂ) : AnalyticOnNhd ℂ (W p q) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    obtain ⟨hz0, hz1⟩ := hbranch z hz
    exact ((differentiableAt_id.cpow_const hz0).mul
      ((differentiableAt_const _ |>.sub differentiableAt_id).cpow_const hz1)).differentiableWithinAt
  have hnonzero (p q z : ℂ) (hz : z ∈ U) : W p q z ≠ 0 := by
    obtain ⟨hz0, hz1⟩ := hbranch z hz
    exact mul_ne_zero (fun h => slitPlane_ne_zero hz0 ((cpow_eq_zero_iff _ _).mp h).1)
      (fun h => slitPlane_ne_zero hz1 ((cpow_eq_zero_iff _ _).mp h).1)
  have hproduct (z : ℂ) (hz : z ∈ U) : W l m z * W (-l) (-m) z = 1 := by
    obtain ⟨hz0, hz1⟩ := hbranch z hz
    have h0 : z ^ l ≠ 0 := fun h => slitPlane_ne_zero hz0 ((cpow_eq_zero_iff _ _).mp h).1
    have h1 : (1 - z) ^ m ≠ 0 :=
      fun h => slitPlane_ne_zero hz1 ((cpow_eq_zero_iff _ _).mp h).1
    simp only [W, cpow_neg]
    rw [mul_mul_mul_comm, mul_inv_cancel₀ h0, mul_inv_cancel₀ h1, mul_one]
  have hmap (α₁ α₂ β₁ β₂ γ₁ γ₂ p q : ℂ) (f : ℂ → ℂ)
      (hx : α₁ + α₂ + β₁ + β₂ + γ₁ + γ₂ = 1)
      (hf : Sol α₁ α₂ β₁ β₂ γ₁ γ₂ f) :
      Sol (α₁ + p) (α₂ + p) (β₁ + q) (β₂ + q) (γ₁ - p - q) (γ₂ - p - q) (F p q f) := by
    have hW' : ContDiffOn ℂ 2 (W p q) U := fun z hz =>
      (hW p q z hz).contDiffAt.contDiffWithinAt
    refine ⟨(hW'.mul hf.1).congr (fun z hz => indicator_of_mem hz _), ?_, ?_⟩
    · intro z hz
      have hF : F p q f =ᶠ[𝓝 z] fun w => W p q w * f w := by
        filter_upwards [hU.mem_nhds hz] with w hw using indicator_of_mem hw _
      obtain ⟨hz0, hz1⟩ := hbranch z hz
      have he := riemann_gauge_shift (l := p) (m := q) hx
        ((hf.1 z hz).contDiffAt (hU.mem_nhds hz)) hz0 hz1 (hf.2.1 z hz)
      simpa only [riemannNormalOperator, hF.iteratedDeriv_eq 2, hF.deriv_eq, hF.eq_of_nhds]
        using he
    · intro z hz
      exact indicator_of_notMem hz _
  let L : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := F l m
      map_add' := fun f g => by
        funext z
        by_cases hz : z ∈ U <;> simp [F, hz, mul_add]
      map_smul' := fun c f => by
        funext z
        by_cases hz : z ∈ U <;> simp [F, hz, mul_left_comm] }
  have hL (f : ℂ → ℂ) (z : ℂ) : L f z = F l m f z := rfl
  refine ⟨L, fun f z => rfl, fun f hf => hmap _ _ _ _ _ _ _ _ f hfuchs hf, ?_, ?_⟩
  · intro f hf g hg he
    funext z
    by_cases hz : z ∈ U
    · apply mul_left_cancel₀ (hnonzero l m z hz)
      simpa only [hL, F, indicator_of_mem hz] using congrFun he z
    · exact ((show Sol a₁ a₂ b₁ b₂ c₁ c₂ f from hf).2.2 z hz).trans
        ((show Sol a₁ a₂ b₁ b₂ c₁ c₂ g from hg).2.2 z hz).symm
  · intro g hg
    let f := F (-l) (-m) g
    have hs : (a₁ + l) + (a₂ + l) + (b₁ + m) + (b₂ + m) +
        (c₁ - l - m) + (c₂ - l - m) = 1 := by linear_combination hfuchs
    have hf := hmap _ _ _ _ _ _ (-l) (-m) g hs hg
    have hc₁ : (c₁ - l - m) - -l - -m = c₁ := by ring
    have hc₂ : (c₂ - l - m) - -l - -m = c₂ := by ring
    have hf' : Sol a₁ a₂ b₁ b₂ c₁ c₂ f := by
      simpa only [add_neg_cancel_right, hc₁, hc₂] using hf
    refine ⟨f, hf', ?_⟩
    funext z
    by_cases hz : z ∈ U
    · simp only [hL, F, f, indicator_of_mem hz, ← mul_assoc, hproduct z hz, one_mul]
    · simp only [hL, F, indicator_of_notMem hz, hg.2.2 z hz]

/-- The cross-ratio map `T z = (z - α)(β - γ)/((z - γ)(β - α))` used for the Gauss form of a
Riemann equation and its inverse `S w = (wγ - kα)/(w - k)`, `k = (β - γ)/(β - α)`. -/
private theorem riemannGaussMap_inverse {α β γ k : ℂ} {T S : ℂ → ℂ} (hαβ : α ≠ β)
    (hαγ : α ≠ γ) (hβγ : β ≠ γ) (hT : ∀ z, T z = (z - α) * (β - γ) / ((z - γ) * (β - α)))
    (hk : k = (β - γ) / (β - α)) (hS : ∀ w, S w = (w * γ - k * α) / (w - k)) :
    (∀ z, z - γ ≠ 0 → T z - k ≠ 0 ∧ S (T z) = z) ∧ ∀ w, w - k ≠ 0 → T (S w) = w := by
  have hbα := sub_ne_zero.mpr hαβ.symm
  have hbγ := sub_ne_zero.mpr hβγ
  have hk0 : k ≠ 0 := hk ▸ div_ne_zero hbγ hbα
  have hTform (z : ℂ) : T z = k * (z - α) / (z - γ) := by
    rw [hT, hk, div_mul_eq_mul_div, div_div, mul_comm (β - γ), mul_comm (β - α)]
  have hTsub (z : ℂ) (hz : z - γ ≠ 0) : T z - k = k * (γ - α) / (z - γ) := by
    rw [hTform]
    field_simp
    ring
  have hTreg (z : ℂ) (hz : z - γ ≠ 0) : T z - k ≠ 0 := by
    rw [hTsub z hz]
    exact div_ne_zero (mul_ne_zero hk0 (sub_ne_zero.mpr hαγ.symm)) hz
  refine ⟨fun z hz => ⟨hTreg z hz, ?_⟩, fun w hw => ?_⟩
  · rw [hS]
    apply (div_eq_iff (hTreg z hz)).mpr
    rw [hTsub z hz, hTform]
    field_simp
    ring
  · have hSsub : S w - γ = k * (γ - α) / (w - k) := by
      rw [hS]
      field_simp
      ring
    rw [hTform]
    apply (div_eq_iff (by rw [hSsub]
                          exact div_ne_zero (mul_ne_zero hk0 (sub_ne_zero.mpr hαγ.symm)) hw)).mpr
    rw [hSsub, hS]
    field_simp
    ring

/-- The image `T '' U` of an open set avoiding `γ` under the cross-ratio map of
`riemannGaussMap_inverse` is open, avoids `k`, and is mapped back into `U` by `S`. -/
private theorem isOpen_image_riemannGaussMap {α β γ k : ℂ} {T S : ℂ → ℂ} {U : Set ℂ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hT : ∀ z, T z = (z - α) * (β - γ) / ((z - γ) * (β - α)))
    (hk : k = (β - γ) / (β - α)) (hS : ∀ w, S w = (w * γ - k * α) / (w - k))
    (hU : IsOpen U) (hregular : ∀ z ∈ U, z ≠ γ) :
    (∀ w ∈ T '' U, w - k ≠ 0 ∧ S w ∈ U) ∧ IsOpen (T '' U) := by
  obtain ⟨hinv, hinv'⟩ := riemannGaussMap_inverse hαβ hαγ hβγ hT hk hS
  have hV (w : ℂ) (hw : w ∈ T '' U) : w - k ≠ 0 ∧ S w ∈ U := by
    obtain ⟨z, hz, rfl⟩ := hw
    have hn := sub_ne_zero.mpr (hregular z hz)
    exact ⟨(hinv z hn).1, by rwa [(hinv z hn).2]⟩
  refine ⟨hV, ?_⟩
  have he : T '' U = {w | w - k ≠ 0} ∩ S ⁻¹' U := by
    ext w
    exact ⟨hV w, fun ⟨hn, hu⟩ => ⟨S w, hu, hinv' w hn⟩⟩
  have hc : ContinuousOn S {w | w - k ≠ 0} := by
    intro w hw
    have hn : w - k ≠ 0 := hw
    exact (show ContinuousAt S w by rw [funext hS]; fun_prop).continuousWithinAt
  rw [he]
  exact hc.isOpen_inter_preimage (isOpen_ne_fun (by fun_prop) continuous_const) hU

/-- The exponent gauge `W z = ((z - α)/(z - γ))^a₁ ((z - β)/(z - γ))^b₁` is twice
differentiable and nonvanishing where both ratios lie in the slit plane. -/
private theorem contDiffOn_riemannGaussWeight {α β γ a₁ b₁ : ℂ} {U : Set ℂ}
    (hregular : ∀ z ∈ U, z ≠ γ)
    (hbranch : ∀ z ∈ U, (z - α) / (z - γ) ∈ slitPlane ∧ (z - β) / (z - γ) ∈ slitPlane) :
    ContDiffOn ℂ 2 (fun z => ((z - α) / (z - γ)) ^ a₁ * ((z - β) / (z - γ)) ^ b₁) U ∧
      ∀ z ∈ U, ((z - α) / (z - γ)) ^ a₁ * ((z - β) / (z - γ)) ^ b₁ ≠ 0 := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hn := sub_ne_zero.mpr (hregular z hz)
    obtain ⟨hslit₁, hslit₂⟩ := hbranch z hz
    have h1 := ((analyticAt_id.sub analyticAt_const).div
      (analyticAt_id.sub analyticAt_const) hn).cpow (g := fun _ : ℂ => a₁)
        analyticAt_const hslit₁
    have h2 := ((analyticAt_id.sub analyticAt_const).div
      (analyticAt_id.sub analyticAt_const) hn).cpow (g := fun _ : ℂ => b₁)
        analyticAt_const hslit₂
    exact (h1.mul h2).contDiffAt.contDiffWithinAt
  · obtain ⟨hslit₁, hslit₂⟩ := hbranch z hz
    exact mul_ne_zero (fun h => slitPlane_ne_zero hslit₁ ((cpow_eq_zero_iff _ _).mp h).1)
      (fun h => slitPlane_ne_zero hslit₂ ((cpow_eq_zero_iff _ _).mp h).1)

/-- The scale factor `W (T')² / (T (1 - T))` relating the Papperitz operator to the Gauss
operator under the cross-ratio map `T` is nonzero away from the marked points. -/
private theorem riemannGaussScale_ne_zero {α β γ w z : ℂ} {T : ℂ → ℂ} (hαβ : α ≠ β)
    (hαγ : α ≠ γ) (hβγ : β ≠ γ) (hT : ∀ z, T z = (z - α) * (β - γ) / ((z - γ) * (β - α)))
    (hzα : z ≠ α) (hzβ : z ≠ β) (hzγ : z ≠ γ) (hw : w ≠ 0) :
    w * (deriv T z) ^ 2 / (T z * (1 - T z)) ≠ 0 := by
  have hbα := sub_ne_zero.mpr hαβ.symm
  have haγ := sub_ne_zero.mpr hαγ
  have hbγ := sub_ne_zero.mpr hβγ
  set k := (β - γ) / (β - α) with hk
  have hk0 : k ≠ 0 := div_ne_zero hbγ hbα
  have hn := sub_ne_zero.mpr hzγ
  have hd : HasDerivAt T (k * (α - γ) / (z - γ) ^ 2) z := by
    have hTform : T = fun z => k * (z - α) / (z - γ) := by
      funext z
      rw [hT, hk, div_mul_eq_mul_div, div_div, mul_comm (β - γ), mul_comm (β - α)]
    rw [hTform]
    have h := (((hasDerivAt_id z).sub_const α).const_mul k).div
      ((hasDerivAt_id z).sub_const γ) hn
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hz₀ : T z ≠ 0 := by
    rw [hT]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hzα) hbγ) (mul_ne_zero hn hbα)
  have hz₁ : 1 - T z = (γ - α) * (z - β) / ((z - γ) * (β - α)) := by
    rw [hT]
    field_simp
    ring
  rw [hd.deriv, hz₁]
  exact div_ne_zero (mul_ne_zero hw
    (pow_ne_zero _ (div_ne_zero (mul_ne_zero hk0 haγ) (pow_ne_zero _ hn))))
    (mul_ne_zero hz₀ (div_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr hαγ.symm) (sub_ne_zero.mpr hzβ)) (mul_ne_zero hn hbα)))

/-- Every finite-three-singularity Riemann equation is linearly equivalent to the
Gauss equation after the explicit cross-ratio and exponent gauge. No nonresonance
hypothesis is needed for an equivalence of differential-equation solution spaces.
Kristensson, Chapter 4, §4.3.1, (4.3), pp. 49–50, and Theorem 4.1, pp. 52–55;
Chapter 5, §5.1, pp. 63–69; DLMF 15.11.7. -/
theorem exists_linearMap_bijOn_riemannSolutions_gauss
    (α β γ a₁ a₂ b₁ b₂ c₁ c₂ : ℂ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hfuchs : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1)
    {U : Set ℂ} (hU : IsOpen U)
    (hregular : ∀ z ∈ U, z ≠ α ∧ z ≠ β ∧ z ≠ γ)
    (hbranch : ∀ z ∈ U,
      (z - α) / (z - γ) ∈ slitPlane ∧ (z - β) / (z - γ) ∈ slitPlane) :
    let T := fun z : ℂ => (z - α) * (β - γ) / ((z - γ) * (β - α))
    let V := T '' U
    let A := a₁ + b₁ + c₁
    let B := a₁ + b₁ + c₂
    let C := 1 + a₁ - a₂
    ∃ L : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ),
      (∀ f z, L f z = U.indicator (fun w =>
        ((w - α) / (w - γ)) ^ a₁ * ((w - β) / (w - γ)) ^ b₁ * f (T w)) z) ∧
      BijOn L
        {f | ContDiffOn ℂ 2 f V ∧ (∀ z ∈ V, gaussOperator A B C f z = 0) ∧
          ∀ z, z ∉ V → f z = 0}
        (riemannSolutions α β γ a₁ a₂ b₁ b₂ c₁ c₂ U ∩
          {f | ∀ z, z ∉ U → f z = 0}) := by
  let T (z : ℂ) := (z - α) * (β - γ) / ((z - γ) * (β - α))
  let V := T '' U
  let W (z : ℂ) := ((z - α) / (z - γ)) ^ a₁ * ((z - β) / (z - γ)) ^ b₁
  let k := (β - γ) / (β - α)
  let S (w : ℂ) := (w * γ - k * α) / (w - k)
  let A := a₁ + b₁ + c₁
  let B := a₁ + b₁ + c₂
  let C := 1 + a₁ - a₂
  have hbα := sub_ne_zero.mpr hαβ.symm
  have hγ (z : ℂ) (hz : z ∈ U) : z ≠ γ := (hregular z hz).2.2
  obtain ⟨hinv, hTS⟩ := riemannGaussMap_inverse (T := T) (S := S) hαβ hαγ hβγ
    (fun _ => rfl) rfl (fun _ => rfl)
  have hST (z : ℂ) (hz : z - γ ≠ 0) : S (T z) = z := (hinv z hz).2
  obtain ⟨hV, hVo⟩ := isOpen_image_riemannGaussMap (T := T) (S := S) hαβ hαγ hβγ
    (fun _ => rfl) rfl (fun _ => rfl) hU hγ
  have hTmap : MapsTo T U V := fun z hz => ⟨z, hz, rfl⟩
  have hSmap : MapsTo S V U := fun w hw => (hV w hw).2
  have hdT : ContDiffOn ℂ 2 T U := by
    intro z hz
    have hn := mul_ne_zero (sub_ne_zero.mpr (hregular z hz).2.2) hbα
    exact (show ContDiffAt ℂ 2 T z by dsimp only [T]; fun_prop).contDiffWithinAt
  have hdS : ContDiffOn ℂ 2 S V := by
    intro w hw
    have hn := (hV w hw).1
    exact (show ContDiffAt ℂ 2 S w by dsimp only [S]; fun_prop).contDiffWithinAt
  obtain ⟨hdW, hW⟩ : ContDiffOn ℂ 2 W U ∧ ∀ z ∈ U, W z ≠ 0 :=
    contDiffOn_riemannGaussWeight hγ hbranch
  have hscale (z : ℂ) (hz : z ∈ U) :
      W z * (deriv T z) ^ 2 / (T z * (1 - T z)) ≠ 0 :=
    riemannGaussScale_ne_zero hαβ hαγ hβγ (fun _ => rfl) (hregular z hz).1 (hregular z hz).2.1
      (hregular z hz).2.2 (hW z hz)
  let L : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun f => U.indicator (fun z => W z * f (T z))
      map_add' := fun f g => by
        funext z
        by_cases hz : z ∈ U <;> simp [hz, mul_add]
      map_smul' := fun c f => by
        funext z
        by_cases hz : z ∈ U <;> simp [hz, mul_left_comm] }
  have hL (f : ℂ → ℂ) (z : ℂ) : L f z = U.indicator (fun w => W w * f (T w)) z := rfl
  have hcov (f : ℂ → ℂ) (hf : ContDiffOn ℂ 2 f V) (z : ℂ) (hz : z ∈ U) :
      riemannOperator α β γ a₁ a₂ b₁ b₂ c₁ c₂ (L f) z =
        W z * (deriv T z) ^ 2 / (T z * (1 - T z)) * gaussOperator A B C f (T z) := by
    have he : L f =ᶠ[𝓝 z] fun w => W w * f (T w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      rw [hL, indicator_of_mem hw]
    rw [riemannOperator_congr_germ _ _ _ _ _ _ _ _ _ he]
    obtain ⟨hslit₁, hslit₂⟩ := hbranch z hz
    exact riemannOperator_eq_gaussOperator hαβ hαγ hβγ (hregular z hz).2.2 hfuchs
      hslit₁ hslit₂ f ((hf _ (hTmap hz)).contDiffAt (hVo.mem_nhds (hTmap hz)))
  refine ⟨L, fun f z => rfl, ?_, ?_, ?_⟩
  · rintro f ⟨hf, hfe, _⟩
    have hdiff : ContDiffOn ℂ 2 (L f) U := (hdW.mul (hf.comp hdT hTmap)).congr
      (fun z hz => (hL f z).trans (indicator_of_mem hz _))
    refine ⟨⟨hdiff, ?_⟩, fun z hz => by rw [hL, indicator_of_notMem hz]⟩
    intro z hz
    rw [hcov f hf z hz, hfe _ (hTmap hz), mul_zero]
  · rintro f ⟨_, _, hf⟩ g ⟨_, _, hg⟩ he
    funext w
    by_cases hw : w ∈ V
    · apply mul_left_cancel₀ (hW (S w) (hSmap hw))
      simpa only [hL, indicator_of_mem (hSmap hw), hTS w (hV w hw).1] using congrFun he (S w)
    · rw [hf w hw, hg w hw]
  · rintro g ⟨⟨hg, hge⟩, hg₀⟩
    let f := V.indicator (fun w => g (S w) / W (S w))
    have hf : ContDiffOn ℂ 2 f V :=
      ((hg.comp hdS hSmap).div (hdW.comp hdS hSmap) (fun w hw => hW _ (hSmap hw))).congr
        (fun w hw => indicator_of_mem hw _)
    have hLf : L f = g := by
      funext z
      by_cases hz : z ∈ U
      · simp only [hL, f, indicator_of_mem hz, indicator_of_mem (hTmap hz),
          hST z (sub_ne_zero.mpr (hregular z hz).2.2)]
        field_simp [hW z hz]
      · rw [hL, indicator_of_notMem hz, hg₀ z hz]
    refine ⟨f, ⟨hf, ?_, fun w hw => indicator_of_notMem hw _⟩, hLf⟩
    rintro w ⟨z, hz, rfl⟩
    apply (mul_eq_zero.mp _).resolve_left (hscale z hz)
    rw [← hcov f hf z hz, hLf]
    exact hge z hz

end DLMF.Hypergeometric
