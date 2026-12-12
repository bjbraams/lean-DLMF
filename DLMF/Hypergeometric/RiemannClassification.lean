/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Singularities
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Identifying a three-singularity equation from its exponent data

The rational Fuchsian classification fixes every normalized coefficient: unlike
Heun's four-singularity case, no accessory parameter remains. The finite triple
is the Papperitz operator, and the normalized triple `0,1,infinity` is Gauss's
equation. Sources: Kristensson, *Second Order Differential Equations*, Chapter 4,
§4.3, pp. 49–55; Olver, *Asymptotics and Special Functions*, Chapter 5,
Theorem 8.1, pp. 156–158.

## Main results

* `coefficients_eq_gauss_of_regularSingular`: Finite regular singularities at zero and one with the
  Gauss indicial data and a regular infinity give exactly the Gauss coefficients
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace DLMF.Hypergeometric

/-- Factor a vanishing analytic function locally by the displacement from its zero. -/
private theorem analyticAt_factor_sub {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧
      (fun z => f z) =ᶠ[𝓝 c] (fun z => f c + (z - c) * G z) := by
  let F (z : ℂ) := f (z + c)
  have hF : AnalyticAt ℂ F 0 := by
    exact hf.fun_comp_of_eq (f := fun z : ℂ => z + c) (by fun_prop) (by simp)
  obtain ⟨G, hG, he⟩ := hF.exists_eventuallyEq_sum_add_pow_mul 1
  let V (z : ℂ) := G (z - c)
  have hV : AnalyticAt ℂ V c := by
    exact hG.fun_comp_of_eq (f := fun z : ℂ => z - c) (by fun_prop) (by simp)
  refine ⟨V, hV, ?_⟩
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have h : ContinuousAt (fun z : ℂ => z - c) c := by fun_prop
    have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 (c - c)) := h.tendsto
    simpa only [sub_self] using ht
  filter_upwards [ht.eventually he] with z hz
  simpa only [F, V, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, Nat.factorial_zero,
    Nat.cast_one, div_one, one_smul, iteratedDeriv_zero, smul_eq_mul, one_mul, sub_add_cancel,
    zero_add]
    using hz

/-- Replace the values at zero and one by the two prescribed extensions. -/
private def extendAtZeroOne (f : ℂ → ℂ) (v₀ v₁ : ℂ) (z : ℂ) : ℂ :=
  if z = 0 then v₀ else if z = 1 then v₁ else f z

/-- Compatible local extensions at zero and one give an entire function. -/
private theorem analyticOnNhd_extendAtZeroOne {f u v : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f ({0, 1} : Set ℂ)ᶜ)
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 1)
    (h₀ : f =ᶠ[𝓝[≠] 0] u) (h₁ : f =ᶠ[𝓝[≠] 1] v) :
    AnalyticOnNhd ℂ (extendAtZeroOne f (u 0) (v 1)) univ := by
  intro z _
  by_cases hz₀ : z = 0
  · subst z
    apply hu.congr
    change ∀ᶠ w in 𝓝 (0 : ℂ), u w = extendAtZeroOne f (u 0) (v 1) w
    rw [← nhdsNE_sup_pure (0 : ℂ), eventually_sup]
    refine ⟨?_, by simp [extendAtZeroOne]⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_ne_nhds zero_ne_one), h₀]
      with w hw₀ hw₁ hw
    simpa [extendAtZeroOne, show w ≠ 0 from hw₀, hw₁] using hw.symm
  by_cases hz₁ : z = 1
  · subst z
    apply hv.congr
    change ∀ᶠ w in 𝓝 (1 : ℂ), v w = extendAtZeroOne f (u 0) (v 1) w
    rw [← nhdsNE_sup_pure (1 : ℂ), eventually_sup]
    refine ⟨?_, by simp [extendAtZeroOne]⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_ne_nhds one_ne_zero), h₁]
      with w hw₁ hw₀ hw
    simpa [extendAtZeroOne, hw₀, show w ≠ 1 from hw₁] using hw.symm
  apply (hf z (by simp [hz₀, hz₁])).congr
  filter_upwards [eventually_ne_nhds hz₀, eventually_ne_nhds hz₁] with w hw₀ hw₁
  simp [extendAtZeroOne, hw₀, hw₁]

/-- Inversion sends the cocompact filter to the punctured neighborhood of zero. -/
private theorem tendsto_inv_cocompact_punctured :
    Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) :=
      (tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop
    simpa only [norm_inv] using h
  · filter_upwards [isCompact_singleton (x := (0 : ℂ)) |>.compl_mem_cocompact] with z hz
    exact inv_ne_zero (show z ≠ 0 from hz)

/-- Points escaping every compact set eventually avoid zero and one. -/
private theorem eventually_ne_zero_one_cocompact :
    ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 ∧ z ≠ 1 := by
  have h : ∀ᶠ z : ℂ in cocompact ℂ, z ∈ ({0, 1} : Set ℂ)ᶜ :=
    ((Set.finite_singleton (1 : ℂ)).insert 0).isCompact.compl_mem_cocompact
  filter_upwards [h] with z hz
  simpa using hz

/-- The first derivative coefficient after inversion includes the cubic chain-rule correction. -/
private theorem reciprocal_raw_one (p q : ℂ → ℂ) (t : ℂ) :
    linearODEReciprocalRaw ![q, p] 1 t = 2 * t ^ 3 - p t⁻¹ * t ^ 2 := by
  have hd : ∀ z : ℂ, deriv (fun z : ℂ => z⁻¹ - t) z = -(z ^ 2)⁻¹ := by
    intro z
    rw [deriv_sub_const, deriv_inv]
  have hfun : (deriv fun z : ℂ => z⁻¹ - t) = fun z : ℂ => -(z ^ 2)⁻¹ := funext hd
  have he : deriv (fun z : ℂ => -(z ^ 2)⁻¹) t⁻¹ = 2 * t ^ 3 := by
    rw [show (fun z : ℂ => -(z ^ 2)⁻¹) = fun z : ℂ => -(z ^ (-2 : ℤ)) by
      funext z; simp]
    rw [deriv.fun_neg, deriv_zpow]
    norm_num
  have h2 : iteratedDeriv 2 (fun z : ℂ => z⁻¹ - t) t⁻¹ = 2 * t ^ 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hfun, he]
  unfold linearODEReciprocalRaw linearODEValue
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    iteratedDeriv_zero, iteratedDeriv_one]
  rw [h2, hd]
  simp only [inv_inv, sub_self, mul_zero, zero_add, inv_pow, mul_neg]
  ring

/-- The highest derivative coefficient after inversion is the fourth power of the new coordinate.
-/
private theorem reciprocal_raw_two (p q : ℂ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    linearODEReciprocalRaw ![q, p] 2 t = t ^ 4 := by
  let F (z : ℂ) := (z⁻¹ - t) ^ 2 / 2
  let R (z : ℂ) := -(z ^ 2)⁻¹
  have h₀ : F t⁻¹ = 0 := by simp [F]
  have hD (z : ℂ) (hz : z ≠ 0) : HasDerivAt (fun w : ℂ => w⁻¹ - t) (R z) z :=
    (hasDerivAt_inv hz).sub_const t
  have hR : DifferentiableAt ℂ R t⁻¹ := by
    have h := (hasDerivAt_pow 2 t⁻¹).differentiableAt
    exact (h.inv (pow_ne_zero _ (inv_ne_zero ht))).neg
  have hder : EqOn (deriv F) (fun z => (z⁻¹ - t) * R z) ({0} : Set ℂ)ᶜ := by
    intro z hz
    have H := ((hD z hz).fun_pow 2).div_const 2
    have he : (2 : ℂ) * (z⁻¹ - t) ^ (2 - 1 : ℕ) * R z / 2 =
        (z⁻¹ - t) * R z := by ring
    simpa only [F, Nat.cast_ofNat, he] using H.deriv
  have h₁ : deriv F t⁻¹ = 0 := by
    rw [hder (show t⁻¹ ∈ ({0} : Set ℂ)ᶜ from inv_ne_zero ht)]
    simp
  have h₂ : iteratedDeriv 2 F t⁻¹ = t ^ 4 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hder.deriv isOpen_compl_singleton (show t⁻¹ ∈ ({0} : Set ℂ)ᶜ from inv_ne_zero ht)]
    have H := (hD _ (inv_ne_zero ht)).fun_mul hR.hasDerivAt
    rw [H.deriv]
    simp only [inv_inv, sub_self, zero_mul, add_zero, R, inv_pow, neg_mul_neg]
    ring
  unfold linearODEReciprocalRaw linearODEValue
  simp only [show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat]
  change iteratedDeriv 2 F t⁻¹ +
    ∑ j : Fin 2, ![q, p] j t⁻¹ * iteratedDeriv j.val F t⁻¹ = t ^ 4
  simp [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h₀, h₁, h₂]

/-- Express the normalized first derivative coefficient at infinity in the inverted variable. -/
private theorem tendsto_p_inverse_div {p q : ℂ → ℂ}
    (hinfty : LinearODEAtMostRegularAtInfinity ![q, p]) :
    ∃ P : ℂ, Tendsto (fun t : ℂ => p t⁻¹ / t) (𝓝[≠] 0) (𝓝 P) := by
  obtain ⟨A, hA, he⟩ := hinfty (1 : Fin 2)
  have H := ((continuousAt_const (x := (0 : ℂ)) (y := (2 : ℂ))).sub hA.continuousAt).tendsto
  refine ⟨2 - A 0, (H.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with t ht ht₀
  change t ≠ 0 at ht₀
  change (t - 0) ^ (2 - 1 : ℕ) *
    (linearODEReciprocalRaw ![q, p] 1 t / linearODEReciprocalRaw ![q, p] 2 t) = A t at ht
  change 2 - A t = p t⁻¹ / t
  rw [← ht, sub_zero, show (2 - 1 : ℕ) = 1 by decide, pow_one,
    reciprocal_raw_one p q t, reciprocal_raw_two p q ht₀]
  field_simp [ht₀]
  ring

/-- Finite regular singularities at zero and one with the Gauss indicial data and
a regular infinity give exactly the Gauss coefficients. The infinity product is
specified as an analytic germ, not by a totalized point evaluation of `q`.
Kristensson, Chapter 4, (4.3), pp. 49–50; Olver, Chapter 5, Theorem 8.1. -/
theorem coefficients_eq_gauss_of_regularSingular {a b c : ℂ} {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p ({0, 1} : Set ℂ)ᶜ)
    (hq : AnalyticOnNhd ℂ q ({0, 1} : Set ℂ)ᶜ)
    (hlocal : ∀ i : Fin 2, ∃ P Q : ℂ → ℂ,
      AnalyticAt ℂ P (![0, 1] i) ∧ AnalyticAt ℂ Q (![0, 1] i) ∧
      (fun z => (z - ![0, 1] i) * p z) =ᶠ[𝓝[≠] ![0, 1] i] P ∧
      (fun z => (z - ![0, 1] i) ^ 2 * q z) =ᶠ[𝓝[≠] ![0, 1] i] Q ∧
      P (![0, 1] i) = ![c, a + b + 1 - c] i ∧ Q (![0, 1] i) = 0)
    (hinfty : LinearODEAtMostRegularAtInfinity ![q, p])
    (hproduct : ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧
      (fun t => q t⁻¹ / t ^ 2) =ᶠ[𝓝[≠] 0] Q ∧ Q 0 = a * b) :
    ∀ z : ℂ, z ∉ ({0, 1} : Set ℂ) →
      p z = (c - (a + b + 1) * z) / (z * (1 - z)) ∧
      q z = -(a * b) / (z * (1 - z)) := by
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hp₀, hq₀, hP₀val, hQ₀val⟩ := hlocal 0
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hp₁, hq₁, hP₁val, hQ₁val⟩ := hlocal 1
  simp only [Matrix.cons_val_zero, sub_zero] at hP₀ hQ₀ hp₀ hq₀ hP₀val hQ₀val
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hP₁ hQ₁ hp₁ hq₁ hP₁val hQ₁val
  let d := a + b + 1 - c
  obtain ⟨P, htP⟩ := tendsto_p_inverse_div hinfty
  obtain ⟨U, hU, hUeq⟩ := analyticAt_factor_sub hP₀
  let f (z : ℂ) := (z - 1) * (p z - c / z)
  let f₀ (z : ℂ) := (z - 1) * U z
  let f₁ (z : ℂ) := P₁ z - (z - 1) * (c / z)
  have ha₀ : AnalyticAt ℂ f₀ 0 := (analyticAt_id.sub analyticAt_const).mul hU
  have ha₁ : AnalyticAt ℂ f₁ 1 := by
    have hc : AnalyticAt ℂ (fun z : ℂ => c / z) 1 :=
      analyticAt_const.div analyticAt_id one_ne_zero
    exact hP₁.sub ((analyticAt_id.sub analyticAt_const).mul hc)
  have hfa : AnalyticOnNhd ℂ f ({0, 1} : Set ℂ)ᶜ := by
    intro z hz
    have hn : z ≠ 0 ∧ z ≠ 1 := by simpa using hz
    exact (analyticAt_id.sub analyticAt_const).mul
      ((hp _ hz).sub (analyticAt_const.div analyticAt_id hn.1))
  have hf₀ : f =ᶠ[𝓝[≠] 0] f₀ := by
    filter_upwards [hp₀, nhdsWithin_le_nhds hUeq, self_mem_nhdsWithin] with z h₁ h₂ hz
    change z * p z = P₀ z at h₁
    change P₀ z = P₀ 0 + (z - 0) * U z at h₂
    change z ≠ 0 at hz
    have he : p z - c / z = U z := by
      rw [hP₀val, sub_zero] at h₂
      field_simp [hz]
      linear_combination h₁ + h₂
    simp only [f, f₀, he]
  have hf₁ : f =ᶠ[𝓝[≠] 1] f₁ := by
    filter_upwards [hp₁] with z hz
    change (z - 1) * p z = P₁ z at hz
    simp only [f, f₁, mul_sub, hz]
  let F := extendAtZeroOne f (f₀ 0) (f₁ 1)
  have hF : Differentiable ℂ F := fun z =>
    (analyticOnNhd_extendAtZeroOne hfa ha₀ ha₁ hf₀ hf₁ z (mem_univ z)).differentiableAt
  have hinv := tendsto_inv_cocompact_punctured
  have hi := hinv.mono_right nhdsWithin_le_nhds
  have hone : Tendsto (fun _ : ℂ => (1 : ℂ)) (cocompact ℂ) (𝓝 1) := tendsto_const_nhds
  have hc : Tendsto (fun _ : ℂ => c) (cocompact ℂ) (𝓝 c) := tendsto_const_nhds
  have hPt : Tendsto F (cocompact ℂ) (𝓝 (P - c)) := by
    have he := hone.sub hi
    have ht := he.mul ((htP.comp hinv).sub hc)
    rw [sub_zero, one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ne_zero_one_cocompact] with z hz
    change (1 - z⁻¹) * (p z⁻¹⁻¹ / z⁻¹ - c) = extendAtZeroOne f (f₀ 0) (f₁ 1) z
    rw [inv_inv, extendAtZeroOne, ite_eq_right hz.1, ite_eq_right hz.2]
    dsimp only [f]
    field_simp [hz.1]
  have hFeq := hF.eq_const_of_tendsto_cocompact hPt
  have hF₁ : P - c = d := by
    have h := (congrFun hFeq (1 : ℂ)).symm
    have hv : P₁ 1 = d := hP₁val
    change P - c = extendAtZeroOne f (f₀ 0) (f₁ 1) 1 at h
    simpa only [f₁, extendAtZeroOne, ite_eq_right one_ne_zero, ite_eq_left rfl,
      ite_true, sub_self, zero_mul, sub_zero, hv] using h
  obtain ⟨V₀, hV₀, hV₀eq⟩ := analyticAt_factor_sub hQ₀
  obtain ⟨V₁, hV₁, hV₁eq⟩ := analyticAt_factor_sub hQ₁
  let g (z : ℂ) := z * (z - 1) * q z
  let g₀ (z : ℂ) := (z - 1) * V₀ z
  let g₁ (z : ℂ) := z * V₁ z
  have hga : AnalyticOnNhd ℂ g ({0, 1} : Set ℂ)ᶜ := fun z hz =>
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul (hq z hz)
  have hg₀ : g =ᶠ[𝓝[≠] 0] g₀ := by
    filter_upwards [hq₀, nhdsWithin_le_nhds hV₀eq, self_mem_nhdsWithin] with z h₁ h₂ hz
    change z ^ 2 * q z = Q₀ z at h₁
    change Q₀ z = Q₀ 0 + (z - 0) * V₀ z at h₂
    have he : z * q z = V₀ z := by
      apply mul_left_cancel₀ (show z ≠ 0 from hz)
      rw [hQ₀val, sub_zero, zero_add] at h₂
      linear_combination h₁ + h₂
    change z * (z - 1) * q z = (z - 1) * V₀ z
    linear_combination (z - 1) * he
  have hg₁ : g =ᶠ[𝓝[≠] 1] g₁ := by
    filter_upwards [hq₁, nhdsWithin_le_nhds hV₁eq, self_mem_nhdsWithin] with z h₁ h₂ hz
    change (z - 1) ^ 2 * q z = Q₁ z at h₁
    change Q₁ z = Q₁ 1 + (z - 1) * V₁ z at h₂
    have he : (z - 1) * q z = V₁ z := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (show z ≠ 1 from hz))
      rw [hQ₁val, zero_add] at h₂
      linear_combination h₁ + h₂
    change z * (z - 1) * q z = z * V₁ z
    linear_combination z * he
  let G := extendAtZeroOne g (g₀ 0) (g₁ 1)
  have hG : Differentiable ℂ G := fun z =>
    (analyticOnNhd_extendAtZeroOne hga ((analyticAt_id.sub analyticAt_const).mul hV₀)
      (analyticAt_id.mul hV₁) hg₀ hg₁ z (mem_univ z)).differentiableAt
  obtain ⟨Q, hQa, hQeq, hQval⟩ := hproduct
  have hQt : Tendsto (fun t : ℂ => q t⁻¹ / t ^ 2) (𝓝[≠] 0) (𝓝 (a * b)) := by
    rw [← hQval]
    exact (hQa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hQeq.symm
  have hGt : Tendsto G (cocompact ℂ) (𝓝 (a * b)) := by
    have he := hone.sub hi
    have ht := he.mul (hQt.comp hinv)
    rw [sub_zero, one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ne_zero_one_cocompact] with z hz
    change (1 - z⁻¹) * (q z⁻¹⁻¹ / (z⁻¹) ^ 2) = extendAtZeroOne g (g₀ 0) (g₁ 1) z
    rw [inv_inv, extendAtZeroOne, ite_eq_right hz.1, ite_eq_right hz.2]
    dsimp only [g]
    field_simp [hz.1]
  have hGeq := hG.eq_const_of_tendsto_cocompact hGt
  intro z hz
  have hn : z ≠ 0 ∧ z ≠ 1 := by simpa using hz
  have hz₀ : z ≠ 0 := hn.1
  have hz₁ : 1 - z ≠ 0 := sub_ne_zero.mpr hn.2.symm
  have hpeq := congrFun hFeq z
  rw [hF₁] at hpeq
  simp only [F, extendAtZeroOne, ite_eq_right hn.1, ite_eq_right hn.2, Function.const_apply,
    f, d] at hpeq
  have hqeq := congrFun hGeq z
  simp only [G, extendAtZeroOne, ite_eq_right hn.1, ite_eq_right hn.2, Function.const_apply,
    g] at hqeq
  constructor
  · apply (eq_div_iff (mul_ne_zero hz₀ hz₁)).mpr
    field_simp [hz₀] at hpeq
    linear_combination -hpeq
  · exact (eq_div_iff (mul_ne_zero hz₀ hz₁)).mpr (by linear_combination -hqeq)

end DLMF.Hypergeometric
