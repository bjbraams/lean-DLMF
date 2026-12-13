/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Painleve.Basic.Equations
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Painleve.Basic.Transformations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Okamoto generators for Painlevé VI

The generators `s₁`, `s₂`, `s₃` and Okamoto's transformation.

## Main results

* `IsPainleveVIOn.s₁`, `IsPainleveVIOn.s₂`, `IsPainleveVIOn.s₃`: the transformations `S₁`–`S₃`
  of `PVI` (DLMF 32.7.33–32.7.41).
* `IsPainleveVIOn.okamoto`: the Okamoto transformation (DLMF 32.7.42–32.7.46), corrected.

## Implementation notes

**Correction of 32.7.42–32.7.43.** DLMF prints `α = (θ∞ - 1)²/2` and `A = (Θ∞ - 1)²/2`; with
those values the transformation fails, while `α = θ∞²/2`, `A = Θ∞²/2` make 32.7.46 correct.
-/

public noncomputable section

open Set Filter

open scoped Topology

namespace DLMF.Painleve

/-! ## `PVI` (§32.7(vii)) -/

/-- DLMF 32.7.33, 32.7.36 and 32.7.39, the transformation `S₁` of `PVI`:
`w₁(z₁) = w₀(z₀)/z₀` with `z₁ = 1/z₀`, i.e. `w₁(ζ) = ζ w₀(1/ζ)`, solves `PVI` with
`(α₁, β₁, γ₁, δ₁) = (α₀, β₀, 1/2 - δ₀, 1/2 - γ₀)`. -/
@[dlmf 32.7.E33, dlmf 32.7.E36, dlmf 32.7.E39]
theorem IsPainleveVIOn.s₁ {α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α β γ δ w U) (hU : IsOpen U) :
    IsPainleveVIOn α β (-δ + 1 / 2) (-γ + 1 / 2) (fun ζ => ζ * w ζ⁻¹)
      ((fun ζ : ℂ => ζ⁻¹) ⁻¹' U) := by
  have hsub : (fun ζ : ℂ => ζ⁻¹) ⁻¹' U ⊆ {0}ᶜ := fun ζ hζ (h0 : ζ = 0) =>
    h.ne_zero _ hζ (by simp [h0])
  have hV : IsOpen ((fun ζ : ℂ => ζ⁻¹) ⁻¹' U) := by
    have := ContinuousOn.isOpen_preimage continuousOn_inv₀ isOpen_compl_singleton hsub hU
    exact this
  have hmem (ζ : ℂ) (hζ : ζ ∈ (fun ζ : ℂ => ζ⁻¹) ⁻¹' U) : ζ⁻¹ ∈ U := hζ
  have hz0' (ζ : ℂ) (hζ : ζ ∈ (fun ζ : ℂ => ζ⁻¹) ⁻¹' U) : ζ ≠ 0 := hsub hζ
  refine ⟨?_, hz0', fun ζ hζ h1 => h.ne_one _ (hmem ζ hζ) (by simp [h1]),
    fun ζ hζ => mul_ne_zero (hz0' ζ hζ) (h.w_ne_zero _ (hmem ζ hζ)), fun ζ hζ h' => ?_,
    fun ζ hζ h' => ?_⟩
  rotate_left
  · exact h.w_ne_self _ (hmem ζ hζ) (inv_eq_of_mul_eq_one_right h').symm
  · exact h.w_ne_one _ (hmem ζ hζ) (mul_left_cancel₀ (hz0' ζ hζ) (h'.trans (mul_one ζ).symm))
  refine isODE2SolutionOn_of_hasDerivAt hV (v := fun z => (((-deriv w z⁻¹) + (w z⁻¹ * z)) / z))
      (fun z hz => ?_) (fun z hz => ?_)
  · have hm := hmem z hz
    have hz0 := hz0' z hz
    have hi := hasDerivAt_inv hz0
    have hw := (h.ode.hasDerivAt hm).comp z hi
    have hv := (h.ode.hasDerivAt_deriv _ hm).comp z hi
    have hid := hasDerivAt_id z
    have h0 := h.w_ne_zero _ hm
    have h1 : w z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (h.w_ne_one _ hm)
    have h2 : w z⁻¹ - z⁻¹ ≠ 0 := sub_ne_zero.mpr (h.w_ne_self _ hm)
    have hz1 : z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one _ hm)
    have hc := (hid).mul (hw)
    convert hc using 1
    · funext x
      simp only [Pi.mul_apply,
          id, Function.comp]
    · simp only [
        id, Function.comp]
      generalize deriv w z⁻¹ = b
      generalize w z⁻¹ = a at h0 h1 h2 ⊢
      have h3 : z * a - 1 ≠ 0 := fun h' => h2 (by field_simp; linear_combination h')
      have h4 : z - 1 ≠ 0 := fun h' => hz1 (by field_simp; linear_combination -h')
      have h5 : 1 - z ≠ 0 := fun h' => h4 (by linear_combination -h')
      have h6 : z * a - z ≠ 0 := mul_ne_zero hz0 h1 ∘ (by intro h'; linear_combination h')
      have h7 : 1 - a ≠ 0 := fun h' => h1 (by linear_combination -h')
      have h8 : 1 - z * a ≠ 0 := fun h' => h3 (by linear_combination -h')
      have h9 : 1 - a * z ≠ 0 := fun h' => h3 (by linear_combination -h')
      have h10 : a * z - 1 ≠ 0 := fun h' => h3 (by linear_combination h')
      field_simp
      set_option maxRecDepth 100000 in ring
  · have hm := hmem z hz
    have hz0 := hz0' z hz
    have hi := hasDerivAt_inv hz0
    have hw := (h.ode.hasDerivAt hm).comp z hi
    have hv := (h.ode.hasDerivAt_deriv _ hm).comp z hi
    have hid := hasDerivAt_id z
    have h0 := h.w_ne_zero _ hm
    have h1 : w z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (h.w_ne_one _ hm)
    have h2 : w z⁻¹ - z⁻¹ ≠ 0 := sub_ne_zero.mpr (h.w_ne_self _ hm)
    have hz1 : z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one _ hm)
    have hc := ((((hv).neg).add ((hw).mul (hid))).div (hid) hz0)
    convert hc using 1
    · funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply,
          Pi.div_apply, id, Function.comp]
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply,
        id, painleveVIRhs, Function.comp]
      generalize deriv w z⁻¹ = b
      generalize w z⁻¹ = a at h0 h1 h2 ⊢
      have h3 : z * a - 1 ≠ 0 := fun h' => h2 (by field_simp; linear_combination h')
      have h4 : z - 1 ≠ 0 := fun h' => hz1 (by field_simp; linear_combination -h')
      have h5 : 1 - z ≠ 0 := fun h' => h4 (by linear_combination -h')
      have h6 : z * a - z ≠ 0 := mul_ne_zero hz0 h1 ∘ (by intro h'; linear_combination h')
      have h7 : 1 - a ≠ 0 := fun h' => h1 (by linear_combination -h')
      have h8 : 1 - z * a ≠ 0 := fun h' => h3 (by linear_combination -h')
      have h9 : 1 - a * z ≠ 0 := fun h' => h3 (by linear_combination -h')
      have h10 : a * z - 1 ≠ 0 := fun h' => h3 (by linear_combination h')
      field_simp
      set_option maxRecDepth 100000 in ring

/-- DLMF 32.7.34, 32.7.37 and 32.7.40, the transformation `S₂` of `PVI`:
`w₂(z₂) = 1 - w₀(z₀)` with `z₂ = 1 - z₀`, i.e. `w₂(ζ) = 1 - w₀(1 - ζ)`, solves `PVI` with
`(α₂, β₂, γ₂, δ₂) = (α₀, -γ₀, -β₀, δ₀)`. -/
@[dlmf 32.7.E34, dlmf 32.7.E37, dlmf 32.7.E40]
theorem IsPainleveVIOn.s₂ {α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α β γ δ w U) (hU : IsOpen U) :
    IsPainleveVIOn α (-γ) (-β) δ (fun ζ => 1 - w (1 - ζ)) ((fun ζ : ℂ => 1 - ζ) ⁻¹' U) := by
  have hV : IsOpen ((fun ζ : ℂ => 1 - ζ) ⁻¹' U) := hU.preimage (continuous_const.sub continuous_id)
  have hW := h.ode.affine hV (a := 1) (b := -1) (c := 1) (d := -1) (neg_ne_zero.mpr one_ne_zero)
    (neg_ne_zero.mpr one_ne_zero) (fun ζ hζ => by simpa [sub_eq_add_neg] using hζ)
  have hmem (ζ : ℂ) (hζ : ζ ∈ (fun ζ : ℂ => 1 - ζ) ⁻¹' U) : 1 - ζ ∈ U := hζ
  refine ⟨?_, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · have he : (fun ζ => (w (1 + -1 * ζ) - 1) / -1) = fun ζ => 1 - w (1 - ζ) := by
      funext ζ; rw [show 1 + -1 * ζ = 1 - ζ by ring]; ring
    rw [he] at hW
    refine hW.congr_rhs fun ζ hζ => ?_
    have hm := hmem ζ hζ
    have h0 := h.w_ne_zero _ hm
    have h1 : w (1 - ζ) - 1 ≠ 0 := sub_ne_zero.mpr (h.w_ne_one _ hm)
    have h2 : w (1 - ζ) - (1 - ζ) ≠ 0 := sub_ne_zero.mpr (h.w_ne_self _ hm)
    have hz0 : 1 - ζ ≠ 0 := h.ne_zero _ hm
    have hz1 : 1 - ζ - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one _ hm)
    have hz0' : ζ ≠ 0 := by intro h'; apply hz1; rw [h']; ring
    have hz1' : ζ - 1 ≠ 0 := by intro h'; apply hz0; linear_combination -h'
    have hφ : HasDerivAt (fun ζ : ℂ => 1 - ζ) (-1) ζ := by
      simpa using (hasDerivAt_id ζ).const_sub 1
    have hd : deriv (fun ζ => 1 - w (1 - ζ)) ζ = deriv w (1 - ζ) := by
      have := (((h.ode.hasDerivAt hm).comp (h := fun ζ : ℂ => 1 - ζ) ζ hφ).const_sub 1).deriv
      simp only [Function.comp] at this
      rw [this]; ring
    rw [hd]
    simp only [painleveVIRhs]
    rw [show 1 + -1 * (1 - w (1 - ζ)) = w (1 - ζ) by ring]
    generalize w (1 - ζ) = a at h0 h1 h2 ⊢
    generalize deriv w (1 - ζ) = b
    have h2' : 1 - a - ζ ≠ 0 := by intro h'; apply h2; linear_combination -h'
    have h1' : 1 - a ≠ 0 := by intro h'; apply h1; linear_combination -h'
    have h2'' : a + ζ - 1 ≠ 0 := by intro h'; apply h2; linear_combination h'
    simp only [show (1 : ℂ) + -1 * ζ = 1 - ζ by ring, show (1 : ℂ) - ζ - 1 = -ζ by ring,
      show a - (1 - ζ) = a + ζ - 1 by ring, show (1 : ℂ) - a - 1 = -a by ring]
    field_simp
    ring
  · intro h'; exact h.ne_one _ (hmem ζ hζ) (by rw [h']; ring)
  · intro h'; exact h.ne_zero _ (hmem ζ hζ) (by rw [h']; ring)
  · intro h'; exact h.w_ne_one _ (hmem ζ hζ) (by linear_combination -h')
  · intro h'; exact h.w_ne_zero _ (hmem ζ hζ) (by linear_combination -h')
  · intro h'; exact h.w_ne_self _ (hmem ζ hζ) (by linear_combination -h')

/-- DLMF 32.7.35, 32.7.38 and 32.7.41, the transformation `S₃` of `PVI`:
`w₃(z₃) = 1/w₀(z₀)` with `z₃ = 1/z₀`, i.e. `w₃(ζ) = 1/w₀(1/ζ)`, solves `PVI` with
`(α₃, β₃, γ₃, δ₃) = (-β₀, -α₀, γ₀, δ₀)`. -/
@[dlmf 32.7.E35, dlmf 32.7.E38, dlmf 32.7.E41]
theorem IsPainleveVIOn.s₃ {α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α β γ δ w U) (hU : IsOpen U) :
    IsPainleveVIOn (-β) (-α) γ δ (fun ζ => (w ζ⁻¹)⁻¹) ((fun ζ : ℂ => ζ⁻¹) ⁻¹' U) := by
  have hsub : (fun ζ : ℂ => ζ⁻¹) ⁻¹' U ⊆ {0}ᶜ := fun ζ hζ (h0 : ζ = 0) =>
    h.ne_zero _ hζ (by simp [h0])
  have hV : IsOpen ((fun ζ : ℂ => ζ⁻¹) ⁻¹' U) := by
    have := ContinuousOn.isOpen_preimage continuousOn_inv₀ isOpen_compl_singleton hsub hU
    exact this
  have hmem (ζ : ℂ) (hζ : ζ ∈ (fun ζ : ℂ => ζ⁻¹) ⁻¹' U) : ζ⁻¹ ∈ U := hζ
  have hz0' (ζ : ℂ) (hζ : ζ ∈ (fun ζ : ℂ => ζ⁻¹) ⁻¹' U) : ζ ≠ 0 := hsub hζ
  refine ⟨?_, hz0', fun ζ hζ h1 => h.ne_one _ (hmem ζ hζ) (by simp [h1]),
    fun ζ hζ => inv_ne_zero (h.w_ne_zero _ (hmem ζ hζ)), fun ζ hζ h' => ?_,
    fun ζ hζ h' => ?_⟩
  rotate_left
  · exact h.w_ne_one _ (hmem ζ hζ) (by rw [← inv_inv (w ζ⁻¹), h', inv_one])
  · exact h.w_ne_self _ (hmem ζ hζ) (by rw [← inv_inv (w ζ⁻¹), h'])
  refine isODE2SolutionOn_of_hasDerivAt hV (v := fun z => (deriv w z⁻¹ / ((w z⁻¹ ^ 2) * (z ^ 2))))
      (fun z hz => ?_) (fun z hz => ?_)
  · have hm := hmem z hz
    have hz0 := hz0' z hz
    have hi := hasDerivAt_inv hz0
    have hw := (h.ode.hasDerivAt hm).comp z hi
    have hv := (h.ode.hasDerivAt_deriv _ hm).comp z hi
    have hid := hasDerivAt_id z
    have h0 := h.w_ne_zero _ hm
    have h1 : w z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (h.w_ne_one _ hm)
    have h2 : w z⁻¹ - z⁻¹ ≠ 0 := sub_ne_zero.mpr (h.w_ne_self _ hm)
    have hz1 : z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one _ hm)
    have hc := ((hasDerivAt_const _ 1).div (hw) h0)
    convert hc using 1
    · funext x
      simp only [
          Pi.div_apply, Function.comp]
      ring
    · simp only [
        Function.comp]
      generalize deriv w z⁻¹ = b
      generalize w z⁻¹ = a at h0 h1 h2 ⊢
      have h3 : z * a - 1 ≠ 0 := fun h' => h2 (by field_simp; linear_combination h')
      have h4 : z - 1 ≠ 0 := fun h' => hz1 (by field_simp; linear_combination -h')
      have h5 : 1 - z ≠ 0 := fun h' => h4 (by linear_combination -h')
      have h6 : z * a - z ≠ 0 := mul_ne_zero hz0 h1 ∘ (by intro h'; linear_combination h')
      have h7 : 1 - a ≠ 0 := fun h' => h1 (by linear_combination -h')
      have h8 : 1 - z * a ≠ 0 := fun h' => h3 (by linear_combination -h')
      have h9 : 1 - a * z ≠ 0 := fun h' => h3 (by linear_combination -h')
      have h10 : a * z - 1 ≠ 0 := fun h' => h3 (by linear_combination h')
      field_simp
      set_option maxRecDepth 100000 in ring
  · have hm := hmem z hz
    have hz0 := hz0' z hz
    have hi := hasDerivAt_inv hz0
    have hw := (h.ode.hasDerivAt hm).comp z hi
    have hv := (h.ode.hasDerivAt_deriv _ hm).comp z hi
    have hid := hasDerivAt_id z
    have h0 := h.w_ne_zero _ hm
    have h1 : w z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (h.w_ne_one _ hm)
    have h2 : w z⁻¹ - z⁻¹ ≠ 0 := sub_ne_zero.mpr (h.w_ne_self _ hm)
    have hz1 : z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one _ hm)
    have hc := ((hv).div (((hw).pow 2).mul ((hid).pow 2)) (mul_ne_zero (pow_ne_zero 2 h0)
        (pow_ne_zero 2 hz0)))
    convert hc using 1
    · funext x
      simp only [Pi.mul_apply, Pi.pow_apply,
          Pi.div_apply, id, Function.comp]
    · simp only [Pi.mul_apply, Pi.pow_apply,
        id, Nat.cast_ofNat, Nat.reduceSub, pow_one, painleveVIRhs, Function.comp]
      generalize deriv w z⁻¹ = b
      generalize w z⁻¹ = a at h0 h1 h2 ⊢
      have h3 : z * a - 1 ≠ 0 := fun h' => h2 (by field_simp; linear_combination h')
      have h4 : z - 1 ≠ 0 := fun h' => hz1 (by field_simp; linear_combination -h')
      have h5 : 1 - z ≠ 0 := fun h' => h4 (by linear_combination -h')
      have h6 : z * a - z ≠ 0 := mul_ne_zero hz0 h1 ∘ (by intro h'; linear_combination h')
      have h7 : 1 - a ≠ 0 := fun h' => h1 (by linear_combination -h')
      have h8 : 1 - z * a ≠ 0 := fun h' => h3 (by linear_combination -h')
      have h9 : 1 - a * z ≠ 0 := fun h' => h3 (by linear_combination -h')
      have h10 : a * z - 1 ≠ 0 := fun h' => h3 (by linear_combination h')
      field_simp
      set_option maxRecDepth 100000 in ring

/-- The function `R = z(z-1)W'/(W(W-1)(W-z)) + Θ₀/W + Θ₁/(W-1) + (Θ₂-1)/(W-z)` of the
Okamoto-type transformation of `PVI` (DLMF 32.7.46). -/
private def okamotoR (Θ₀ Θ₁ Θ₂ : ℂ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * (z - 1) * deriv W z / (W z * (W z - 1) * (W z - z)) + Θ₀ / W z +
    Θ₁ / (W z - 1) + (Θ₂ - 1) / (W z - z)

/-- For a solution `W` of `PVI(Θ∞²/2, -Θ₀²/2, Θ₁²/2, (1 - Θ₂²)/2)`, the function `R` of the
Okamoto-type transformation satisfies a Riccati-type equation in `R` and `W`. -/
private lemma hasDerivAt_okamotoR {Θ₀ Θ₁ Θ₂ Θinf : ℂ} {W : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn (Θinf ^ 2 / 2) (-Θ₀ ^ 2 / 2) (Θ₁ ^ 2 / 2) ((1 - Θ₂ ^ 2) / 2) W U)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (okamotoR Θ₀ Θ₁ Θ₂ W)
      (((((((((((((((((((((((((((-3) * (okamotoR Θ₀ Θ₁ Θ₂ W z ^ 2)) * (W z ^ 2)) + (((2 * (okamotoR
      Θ₀ Θ₁ Θ₂ W z ^ 2)) * W z) * z)) + ((2 * (okamotoR Θ₀ Θ₁ Θ₂ W z ^ 2)) * W z)) - ((okamotoR Θ₀
      Θ₁ Θ₂ W z ^ 2) * z)) + (((4 * okamotoR Θ₀ Θ₁ Θ₂ W z) * Θ₀) * W z)) - (((2 * okamotoR Θ₀ Θ₁ Θ₂
      W z) * Θ₀) * z)) - ((2 * okamotoR Θ₀ Θ₁ Θ₂ W z) * Θ₀)) + (((4 * okamotoR Θ₀ Θ₁ Θ₂ W z) * Θ₁) *
      W z)) - (((2 * okamotoR Θ₀ Θ₁ Θ₂ W z) * Θ₁) * z)) + (((4 * okamotoR Θ₀ Θ₁ Θ₂ W z) * Θ₂) * W
      z)) - ((2 * okamotoR Θ₀ Θ₁ Θ₂ W z) * Θ₂)) - ((4 * okamotoR Θ₀ Θ₁ Θ₂ W z) * W z)) + (2 *
      okamotoR Θ₀ Θ₁ Θ₂ W z)) - (Θ₀ ^ 2)) - ((2 * Θ₀) * Θ₁)) - ((2 * Θ₀) * Θ₂)) + (2 * Θ₀)) - (Θ₁ ^
      2)) - ((2 * Θ₁) * Θ₂)) + (2 * Θ₁)) - (Θ₂ ^ 2)) + (2 * Θ₂)) + (Θinf ^ 2)) - 1) / ((2 * z) * (z
      - 1))) z := by
  have hw := h.ode.hasDerivAt hz
  have hv := h.ode.hasDerivAt_deriv z hz
  have h0 := h.w_ne_zero z hz
  have h1 : W z - 1 ≠ 0 := sub_ne_zero.mpr (h.w_ne_one z hz)
  have h2 : W z - z ≠ 0 := sub_ne_zero.mpr (h.w_ne_self z hz)
  have hz0 := h.ne_zero z hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one z hz)
  have hid := hasDerivAt_id z
  have hc := (((((((hid).mul ((hid).sub_const 1)).mul (hv)).div (((hw).mul ((hw).sub_const
      1)).mul ((hw).sub (hid))) (mul_ne_zero (mul_ne_zero h0 h1) h2))).add (((hasDerivAt_const _
      Θ₀).div (hw) h0))).add (((hasDerivAt_const _ Θ₁).div ((hw).sub_const 1) h1))).add
      (((hasDerivAt_const _ (Θ₂ - 1)).div ((hw).sub (hid)) h2))
  convert hc using 1
  · funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
        Pi.div_apply, id, okamotoR]
  simp only [Pi.sub_apply, Pi.mul_apply,
      id, painleveVIRhs]
  simp only [okamotoR]
  generalize deriv W z = b
  generalize W z = a at h0 h1 h2 ⊢
  field_simp
  set_option maxRecDepth 100000 in ring

/-- The derivative of `W` expressed through `R` and `W` (the definition of `R` solved for
`W'`). -/
private lemma hasDerivAt_okamoto_W {Θ₀ Θ₁ Θ₂ Θinf : ℂ} {W : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn (Θinf ^ 2 / 2) (-Θ₀ ^ 2 / 2) (Θ₁ ^ 2 / 2) ((1 - Θ₂ ^ 2) / 2) W U)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt W
      (((((((((((((((okamotoR Θ₀ Θ₁ Θ₂ W z * (W z ^ 3)) - ((okamotoR Θ₀ Θ₁ Θ₂ W z * (W z ^ 2)) * z))
      - (okamotoR Θ₀ Θ₁ Θ₂ W z * (W z ^ 2))) + ((okamotoR Θ₀ Θ₁ Θ₂ W z * W z) * z)) - (Θ₀ * (W z ^
      2))) + ((Θ₀ * W z) * z)) + (Θ₀ * W z)) - (Θ₀ * z)) - (Θ₁ * (W z ^ 2))) + ((Θ₁ * W z) * z)) -
      (Θ₂ * (W z ^ 2))) + (Θ₂ * W z)) + (W z ^ 2)) - W z) / (z * (z - 1))) z := by
  have h0 := h.w_ne_zero z hz
  have h1 : W z - 1 ≠ 0 := sub_ne_zero.mpr (h.w_ne_one z hz)
  have h2 : W z - z ≠ 0 := sub_ne_zero.mpr (h.w_ne_self z hz)
  have hz0 := h.ne_zero z hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one z hz)
  have hid := hasDerivAt_id z
  refine (h.ode.hasDerivAt hz).congr_deriv ?_
  simp only [okamotoR]
  field_simp
  ring

/-- The derivative of the Okamoto transform `w = W + σ/R`, expressed through `R` and `w`. -/
private lemma hasDerivAt_okamoto_w {Θ₀ Θ₁ Θ₂ Θinf σ z : ℂ} {W R w : ℂ → ℂ}
    (hσ : σ = 1 - (Θ₀ + Θ₁ + Θ₂ + Θinf)) (hw : w = fun z => W z + σ / R z)
    (hW : HasDerivAt W
      (((((((((((((((R z * (W z ^ 3)) - ((R z * (W z ^ 2)) * z)) - (R z * (W z ^ 2))) + ((R z * W z)
      * z)) - (Θ₀ * (W z ^ 2))) + ((Θ₀ * W z) * z)) + (Θ₀ * W z)) - (Θ₀ * z)) - (Θ₁ * (W z ^ 2))) +
      ((Θ₁ * W z) * z)) - (Θ₂ * (W z ^ 2))) + (Θ₂ * W z)) + (W z ^ 2)) - W z) / (z * (z - 1))) z)
    (hR : HasDerivAt R
      (((((((((((((((((((((((((((-3) * (R z ^ 2)) * (W z ^ 2)) + (((2 * (R z ^ 2)) * W z) * z)) +
      ((2 * (R z ^ 2)) * W z)) - ((R z ^ 2) * z)) + (((4 * R z) * Θ₀) * W z)) - (((2 * R z) * Θ₀) *
      z)) - ((2 * R z) * Θ₀)) + (((4 * R z) * Θ₁) * W z)) - (((2 * R z) * Θ₁) * z)) + (((4 * R z) *
      Θ₂) * W z)) - ((2 * R z) * Θ₂)) - ((4 * R z) * W z)) + (2 * R z)) - (Θ₀ ^ 2)) - ((2 * Θ₀) *
      Θ₁)) - ((2 * Θ₀) * Θ₂)) + (2 * Θ₀)) - (Θ₁ ^ 2)) - ((2 * Θ₁) * Θ₂)) + (2 * Θ₁)) - (Θ₂ ^ 2)) +
      (2 * Θ₂)) + (Θinf ^ 2)) - 1) / ((2 * z) * (z - 1))) z)
    (hR0 : R z ≠ 0) (hz0 : z ≠ 0) (hz1 : z - 1 ≠ 0) :
    HasDerivAt w
      ((-((((((((((((((((((((-2) * R z) * (w z ^ 3)) + (((2 * R z) * (w z ^ 2)) * z)) + ((2 * R z) *
      (w z ^ 2))) - (((2 * R z) * w z) * z)) + ((2 * Θ₀) * (w z ^ 2))) - (((2 * Θ₀) * w z) * z)) -
      ((2 * Θ₀) * w z)) + ((2 * Θ₀) * z)) + ((2 * Θ₁) * (w z ^ 2))) - (((2 * Θ₁) * w z) * z)) + ((2
      * Θ₂) * (w z ^ 2))) - ((2 * Θ₂) * w z)) + ((3 * (w z ^ 2)) * σ)) - (2 * (w z ^ 2))) - (((2 * w
      z) * σ) * z)) - ((2 * w z) * σ)) + (2 * w z)) + (σ * z))) / ((2 * z) * (z - 1))) z := by
  subst hw hσ
  refine (hW.add ((hasDerivAt_const z _).div hR hR0)).congr_deriv ?_
  beta_reduce
  generalize R z = Rs at hR0 ⊢
  generalize W z = a
  field_simp
  ring

/-- The equation for `R` rewritten in terms of `R` and the transform `w = W + σ/R`. -/
private lemma hasDerivAt_okamotoR_of_transform {Θ₀ Θ₁ Θ₂ Θinf σ z : ℂ} {W R w : ℂ → ℂ}
    (hσ : σ = 1 - (Θ₀ + Θ₁ + Θ₂ + Θinf)) (hw : w = fun z => W z + σ / R z)
    (hR : HasDerivAt R
      (((((((((((((((((((((((((((-3) * (R z ^ 2)) * (W z ^ 2)) + (((2 * (R z ^ 2)) * W z) * z)) +
      ((2 * (R z ^ 2)) * W z)) - ((R z ^ 2) * z)) + (((4 * R z) * Θ₀) * W z)) - (((2 * R z) * Θ₀) *
      z)) - ((2 * R z) * Θ₀)) + (((4 * R z) * Θ₁) * W z)) - (((2 * R z) * Θ₁) * z)) + (((4 * R z) *
      Θ₂) * W z)) - ((2 * R z) * Θ₂)) - ((4 * R z) * W z)) + (2 * R z)) - (Θ₀ ^ 2)) - ((2 * Θ₀) *
      Θ₁)) - ((2 * Θ₀) * Θ₂)) + (2 * Θ₀)) - (Θ₁ ^ 2)) - ((2 * Θ₁) * Θ₂)) + (2 * Θ₁)) - (Θ₂ ^ 2)) +
      (2 * Θ₂)) + (Θinf ^ 2)) - 1) / ((2 * z) * (z - 1))) z)
    (hR0 : R z ≠ 0) (hz0 : z ≠ 0) (hz1 : z - 1 ≠ 0) :
    HasDerivAt R
      ((((((((((((((((((((((((-3) * (R z ^ 2)) * (w z ^ 2)) + (((2 * (R z ^ 2)) * w z) * z)) + ((2 *
      (R z ^ 2)) * w z)) - ((R z ^ 2) * z)) + (((4 * R z) * Θ₀) * w z)) - (((2 * R z) * Θ₀) * z)) -
      ((2 * R z) * Θ₀)) + (((4 * R z) * Θ₁) * w z)) - (((2 * R z) * Θ₁) * z)) + (((4 * R z) * Θ₂) *
      w z)) - ((2 * R z) * Θ₂)) + (((6 * R z) * w z) * σ)) - ((4 * R z) * w z)) - (((2 * R z) * σ) *
      z)) - ((2 * R z) * σ)) + (2 * R z)) - ((2 * Θ₀) * σ)) - ((2 * Θ₁) * σ)) - ((2 * Θ₂) * σ)) - (2
      * (σ ^ 2))) + (2 * σ)) / ((2 * z) * (z - 1))) z := by
  refine hR.congr_deriv ?_
  subst hw hσ
  beta_reduce
  generalize R z = Rs at hR0 ⊢
  generalize W z = a
  field_simp
  ring

/-- The second-order step of the Okamoto-type transformation: the derivative of the
expression for `w'` is the right-hand side of `PVI` with parameters built from
`θ_j = Θ_j + σ/2`. -/
private lemma hasDerivAt_okamoto_deriv {Θ₀ Θ₁ Θ₂ Θinf σ z : ℂ} {R w : ℂ → ℂ}
    (hσ : σ = 1 - (Θ₀ + Θ₁ + Θ₂ + Θinf))
    (hX : HasDerivAt w
      ((-((((((((((((((((((((-2) * R z) * (w z ^ 3)) + (((2 * R z) * (w z ^ 2)) * z)) + ((2 * R z) *
      (w z ^ 2))) - (((2 * R z) * w z) * z)) + ((2 * Θ₀) * (w z ^ 2))) - (((2 * Θ₀) * w z) * z)) -
      ((2 * Θ₀) * w z)) + ((2 * Θ₀) * z)) + ((2 * Θ₁) * (w z ^ 2))) - (((2 * Θ₁) * w z) * z)) + ((2
      * Θ₂) * (w z ^ 2))) - ((2 * Θ₂) * w z)) + ((3 * (w z ^ 2)) * σ)) - (2 * (w z ^ 2))) - (((2 * w
      z) * σ) * z)) - ((2 * w z) * σ)) + (2 * w z)) + (σ * z))) / ((2 * z) * (z - 1))) z)
    (hRX : HasDerivAt R
      ((((((((((((((((((((((((-3) * (R z ^ 2)) * (w z ^ 2)) + (((2 * (R z ^ 2)) * w z) * z)) + ((2 *
      (R z ^ 2)) * w z)) - ((R z ^ 2) * z)) + (((4 * R z) * Θ₀) * w z)) - (((2 * R z) * Θ₀) * z)) -
      ((2 * R z) * Θ₀)) + (((4 * R z) * Θ₁) * w z)) - (((2 * R z) * Θ₁) * z)) + (((4 * R z) * Θ₂) *
      w z)) - ((2 * R z) * Θ₂)) + (((6 * R z) * w z) * σ)) - ((4 * R z) * w z)) - (((2 * R z) * σ) *
      z)) - ((2 * R z) * σ)) + (2 * R z)) - ((2 * Θ₀) * σ)) - ((2 * Θ₁) * σ)) - ((2 * Θ₂) * σ)) - (2
      * (σ ^ 2))) + (2 * σ)) / ((2 * z) * (z - 1))) z)
    (hz0 : z ≠ 0) (hz1 : z - 1 ≠ 0) (hX0 : w z ≠ 0) (hX1 : w z - 1 ≠ 0) (hXz : w z - z ≠ 0) :
    HasDerivAt (fun z =>
      ((-((((((((((((((((((((-2) * R z) * (w z ^ 3)) + (((2 * R z) * (w z ^ 2)) * z)) + ((2 * R z) *
      (w z ^ 2))) - (((2 * R z) * w z) * z)) + ((2 * Θ₀) * (w z ^ 2))) - (((2 * Θ₀) * w z) * z)) -
      ((2 * Θ₀) * w z)) + ((2 * Θ₀) * z)) + ((2 * Θ₁) * (w z ^ 2))) - (((2 * Θ₁) * w z) * z)) + ((2
      * Θ₂) * (w z ^ 2))) - ((2 * Θ₂) * w z)) + ((3 * (w z ^ 2)) * σ)) - (2 * (w z ^ 2))) - (((2 * w
      z) * σ) * z)) - ((2 * w z) * σ)) + (2 * w z)) + (σ * z))) / ((2 * z) * (z - 1))))
      (painleveVIRhs ((Θinf + σ / 2) ^ 2 / 2) (-(Θ₀ + σ / 2) ^ 2 / 2) ((Θ₁ + σ / 2) ^ 2 / 2)
        ((1 - (Θ₂ + σ / 2) ^ 2) / 2) z (w z)
        ((-((((((((((((((((((((-2) * R z) * (w z ^ 3)) + (((2 * R z) * (w z ^ 2)) * z)) + ((2 * R z)
        * (w z ^ 2))) - (((2 * R z) * w z) * z)) + ((2 * Θ₀) * (w z ^ 2))) - (((2 * Θ₀) * w z) * z))
        - ((2 * Θ₀) * w z)) + ((2 * Θ₀) * z)) + ((2 * Θ₁) * (w z ^ 2))) - (((2 * Θ₁) * w z) * z)) +
        ((2 * Θ₂) * (w z ^ 2))) - ((2 * Θ₂) * w z)) + ((3 * (w z ^ 2)) * σ)) - (2 * (w z ^ 2))) -
        (((2 * w z) * σ) * z)) - ((2 * w z) * σ)) + (2 * w z)) + (σ * z))) / ((2 * z) * (z - 1))))
      z := by
  have hid := hasDerivAt_id z
  have hc := ((((((((((((((((((((((hRX).const_mul (-2)).mul ((hX).pow 3)).add ((((hRX).const_mul
      2).mul ((hX).pow 2)).mul (hid))).add (((hRX).const_mul 2).mul ((hX).pow 2))).sub
      ((((hRX).const_mul 2).mul (hX)).mul (hid))).add (((hX).pow 2).const_mul (2 * Θ₀))).sub
      (((hX).const_mul (2 * Θ₀)).mul (hid))).sub ((hX).const_mul (2 * Θ₀))).add ((hid).const_mul
      (2 * Θ₀))).add (((hX).pow 2).const_mul (2 * Θ₁))).sub (((hX).const_mul (2 * Θ₁)).mul
      (hid))).add (((hX).pow 2).const_mul (2 * Θ₂))).sub ((hX).const_mul (2 * Θ₂))).add
      ((((hX).pow 2).const_mul 3).mul_const σ)).sub (((hX).pow 2).const_mul 2)).sub
      ((((hX).const_mul 2).mul_const σ).mul (hid))).sub (((hX).const_mul 2).mul_const σ)).add
      ((hX).const_mul 2)).add ((hid).const_mul σ)).neg).div (((hid).const_mul 2).mul
      ((hid).sub_const 1)) (mul_ne_zero (mul_ne_zero (by norm_num) hz0) hz1))
  refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
      Pi.div_apply, id]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
      id, Nat.cast_ofNat, Nat.reduceSub, pow_one, painleveVIRhs]
  generalize R z = Rs
  generalize w z = X at hX0 hX1 hXz ⊢
  field_simp
  subst hσ
  set_option maxRecDepth 100000 in ring

/-- DLMF 32.7.42–32.7.46, the Okamoto-type transformation of `PVI`, **as corrected**: DLMF
prints `α = (θ∞ - 1)²/2` and `A = (Θ∞ - 1)²/2` in 32.7.42–32.7.43; with those values the
transformation fails (numerical and symbolic checks), while `α = θ∞²/2`, `A = Θ∞²/2` make
32.7.46 correct, with `σ` and `θ_j = Θ_j + σ/2` as in 32.7.44–32.7.45. If `W` solves
`PVI(A, B, C, D)`, `A = Θ∞²/2`, `B = -Θ₀²/2`, `C = Θ₁²/2`, `D = (1 - Θ₂²)/2`, and
`σ = 1 - (Θ₀ + Θ₁ + Θ₂ + Θ∞)`, then `w = W + σ/R`,
`R = z(z-1)W'/(W(W-1)(W-z)) + Θ₀/W + Θ₁/(W-1) + (Θ₂-1)/(W-z)`, solves `PVI` with the
parameters built from `θ_j = Θ_j + σ/2` (where `R ≠ 0` and `w ∉ {0, 1, z}`), and
`σ/(w - W)` also equals the corresponding expression in `w` and the `θ_j`. -/
@[dlmf 32.7.E42, dlmf 32.7.E43, dlmf 32.7.E44, dlmf 32.7.E45, dlmf 32.7.E46]
theorem IsPainleveVIOn.okamoto {Θ₀ Θ₁ Θ₂ Θinf : ℂ} {W : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn (Θinf ^ 2 / 2) (-Θ₀ ^ 2 / 2) (Θ₁ ^ 2 / 2) ((1 - Θ₂ ^ 2) / 2) W U)

    (hR : ∀ z ∈ U, z * (z - 1) * deriv W z / (W z * (W z - 1) * (W z - z)) + Θ₀ / W z +
      Θ₁ / (W z - 1) + (Θ₂ - 1) / (W z - z) ≠ 0)
    (hσ : 1 - (Θ₀ + Θ₁ + Θ₂ + Θinf) ≠ 0) :
    let σ := 1 - (Θ₀ + Θ₁ + Θ₂ + Θinf)
    let R := fun z => z * (z - 1) * deriv W z / (W z * (W z - 1) * (W z - z)) + Θ₀ / W z +
      Θ₁ / (W z - 1) + (Θ₂ - 1) / (W z - z)
    let w := fun z => W z + σ / R z
    let θ₀ := Θ₀ + σ / 2
    let θ₁ := Θ₁ + σ / 2
    let θ₂ := Θ₂ + σ / 2
    let θinf := Θinf + σ / 2
    (∀ z ∈ U, w z ≠ 0 → w z ≠ 1 → w z ≠ z →
      σ / (w z - W z) = z * (z - 1) * deriv w z / (w z * (w z - 1) * (w z - z)) + θ₀ / w z +
        θ₁ / (w z - 1) + (θ₂ - 1) / (w z - z)) ∧
    ∀ V : Set ℂ, IsOpen V → V ⊆ U → (∀ z ∈ V, w z ≠ 0 ∧ w z ≠ 1 ∧ w z ≠ z) →
      IsPainleveVIOn (θinf ^ 2 / 2) (-θ₀ ^ 2 / 2) (θ₁ ^ 2 / 2) ((1 - θ₂ ^ 2) / 2) w V := by
  intro σ R w θ₀ θ₁ θ₂ θinf
  have hσ' : σ ≠ 0 := hσ
  have hRd' : ∀ z ∈ U, HasDerivAt R
      (((((((((((((((((((((((((((-3) * (R z ^ 2)) * (W z ^ 2)) + (((2 * (R z ^ 2)) * W z) * z)) +
      ((2 * (R z ^ 2)) * W z)) - ((R z ^ 2) * z)) + (((4 * R z) * Θ₀) * W z)) - (((2 * R z) * Θ₀) *
      z)) - ((2 * R z) * Θ₀)) + (((4 * R z) * Θ₁) * W z)) - (((2 * R z) * Θ₁) * z)) + (((4 * R z) *
      Θ₂) * W z)) - ((2 * R z) * Θ₂)) - ((4 * R z) * W z)) + (2 * R z)) - (Θ₀ ^ 2)) - ((2 * Θ₀) *
      Θ₁)) - ((2 * Θ₀) * Θ₂)) + (2 * Θ₀)) - (Θ₁ ^ 2)) - ((2 * Θ₁) * Θ₂)) + (2 * Θ₁)) - (Θ₂ ^ 2)) +
      (2 * Θ₂)) + (Θinf ^ 2)) - 1) / ((2 * z) * (z - 1))) z :=
    fun z hz => hasDerivAt_okamotoR h hz
  have hXd : ∀ z ∈ U, HasDerivAt w
      ((-((((((((((((((((((((-2) * R z) * (w z ^ 3)) + (((2 * R z) * (w z ^ 2)) * z)) + ((2 * R z) *
      (w z ^ 2))) - (((2 * R z) * w z) * z)) + ((2 * Θ₀) * (w z ^ 2))) - (((2 * Θ₀) * w z) * z)) -
      ((2 * Θ₀) * w z)) + ((2 * Θ₀) * z)) + ((2 * Θ₁) * (w z ^ 2))) - (((2 * Θ₁) * w z) * z)) + ((2
      * Θ₂) * (w z ^ 2))) - ((2 * Θ₂) * w z)) + ((3 * (w z ^ 2)) * σ)) - (2 * (w z ^ 2))) - (((2 * w
      z) * σ) * z)) - ((2 * w z) * σ)) + (2 * w z)) + (σ * z))) / ((2 * z) * (z - 1))) z :=
    fun z hz => hasDerivAt_okamoto_w rfl rfl (hasDerivAt_okamoto_W h hz) (hRd' z hz) (hR z hz)
      (h.ne_zero z hz) (sub_ne_zero.mpr (h.ne_one z hz))
  refine ⟨fun z hz hw0 hw1 hwz => ?_, fun V hV hVU hV0 => ?_⟩
  · rw [(hXd z hz).deriv]
    have hR0 : R z ≠ 0 := hR z hz
    have hz0 := h.ne_zero z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one z hz)
    have hX1 : w z - 1 ≠ 0 := sub_ne_zero.mpr hw1
    have hXz : w z - z ≠ 0 := sub_ne_zero.mpr hwz
    have hd : w z - W z = σ / R z := by
      simp only [w]
      ring
    rw [hd]
    generalize R z = Rs at hR0 ⊢
    generalize w z = X at hw0 hX1 hXz ⊢
    field_simp
    simp only [θ₀, θ₁, θ₂, σ]
    ring
  · refine ⟨isODE2SolutionOn_of_hasDerivAt hV (v := fun z => ((-((((((((((((((((((((-2) * R z) * (w
      z ^ 3)) + (((2 * R z) * (w z ^ 2)) * z)) + ((2 * R z) * (w z ^ 2))) - (((2 * R z) * w z) *
      z)) + ((2 * Θ₀) * (w z ^ 2))) - (((2 * Θ₀) * w z) * z)) - ((2 * Θ₀) * w z)) + ((2 * Θ₀) * z))
      + ((2 * Θ₁) * (w z ^ 2))) - (((2 * Θ₁) * w z) * z)) + ((2 * Θ₂) * (w z ^ 2))) - ((2 * Θ₂) * w
      z)) + ((3 * (w z ^ 2)) * σ)) - (2 * (w z ^ 2))) - (((2 * w z) * σ) * z)) - ((2 * w z) * σ)) +
      (2 * w z)) + (σ * z))) / ((2 * z) * (z - 1)))) (fun z hz => hXd z (hVU hz))
      (fun z hz => ?_), fun z hz => h.ne_zero z (hVU hz), fun z hz => h.ne_one z (hVU hz),
      fun z hz => (hV0 z hz).1, fun z hz => (hV0 z hz).2.1, fun z hz => (hV0 z hz).2.2⟩
    have hz' := hVU hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one z hz')
    exact hasDerivAt_okamoto_deriv rfl (hXd z hz')
      (hasDerivAt_okamotoR_of_transform rfl rfl (hRd' z hz') (hR z hz') (h.ne_zero z hz') hz1)
      (h.ne_zero z hz') hz1 (hV0 z hz).1 (sub_ne_zero.mpr (hV0 z hz).2.1)
      (sub_ne_zero.mpr (hV0 z hz).2.2)

end DLMF.Painleve

end
