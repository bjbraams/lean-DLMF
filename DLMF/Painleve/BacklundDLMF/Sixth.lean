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
import DLMF.Painleve.BacklundDLMF.SixthGenerators

/-!
# Bäcklund transformations for Painlevé VI (DLMF §32.7(vi))

The quadratic and quartic transformations of Painlevé VI, in the DLMF normalization. The
parameter symmetries and the Okamoto transformation live in
`DLMF.Painleve.BacklundDLMF.SixthGenerators`.

## Main results

* `IsPainleveVIOn.quadratic`: the quadratic transformation (DLMF 32.7.47).
* `IsPainleveVIOn.quartic`, `IsPainleveVIOn.quartic_root`: the quartic transformations
  (DLMF 32.7.48–32.7.50).

## Implementation notes

All maps
 are stated on open sets where their denominators do not vanish. Roots such as `√z`,
`z^{1/4}` and `√w` are replaced by arbitrary functions with the right power and derivative.
-/

public noncomputable section

open Set Filter

open scoped Topology

namespace DLMF.Painleve

/-- Transfer of a derivative through a holomorphic change of variables `φ` with nonzero
derivative: if `u (φ x) = g x` on the open set `U`, then `u' (φ z) = g'(z) / φ'(z)`. -/
private lemma hasDerivAt_of_comp {φ φ' g u : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hφ : ∀ x ∈ U, HasDerivAt φ (φ' x) x) (hφ0 : ∀ x ∈ U, φ' x ≠ 0) {g' z : ℂ} (hz : z ∈ U)
    (hg : HasDerivAt g g' z) (hug : ∀ x ∈ U, u (φ x) = g x) :
    HasDerivAt u (g' / φ' z) (φ z) := by
  have hdiff : DifferentiableOn ℂ φ U := fun x hx =>
    (hφ x hx).differentiableAt.differentiableWithinAt
  have hs : HasStrictDerivAt φ (φ' z) z := by
    have := (hdiff.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt
    rwa [(hφ z hz).deriv] at this
  have hψ := hs.to_localInverse (hφ0 z hz)
  have hψz : HasStrictDerivAt.localInverse φ (φ' z) z hs (hφ0 z hz) (φ z) = z :=
    (hs.eventually_left_inverse (hφ0 z hz)).self_of_nhds
  have hev : ∀ᶠ y in 𝓝 (φ z),
      u y = g (HasStrictDerivAt.localInverse φ (φ' z) z hs (hφ0 z hz) y) := by
    have h2 : ∀ᶠ y in 𝓝 (φ z), HasStrictDerivAt.localInverse φ (φ' z) z hs (hφ0 z hz) y ∈ U :=
      hψ.hasDerivAt.continuousAt.preimage_mem_nhds (by rw [hψz]; exact hU.mem_nhds hz)
    filter_upwards [hs.eventually_right_inverse (hφ0 z hz), h2] with y hy1 hy2
    rw [← hug _ hy2, hy1]
  have hc := (show HasDerivAt g g' (HasStrictDerivAt.localInverse φ (φ' z) z hs (hφ0 z hz) (φ z))
    by rwa [hψz]).comp (φ z) hψ.hasDerivAt
  exact (hc.congr_of_eventuallyEq hev).congr_deriv (div_eq_mul_inv _ _).symm

/-- A second-order ODE transferred through a holomorphic change of variables `ζ = φ(x)` with
nonzero derivative: if `u (φ x) = g x` on `U`, `g' = g₁`, `(g₁/φ')' = g₂` and
`g₂/φ' = F(φ, g, g₁/φ')` on `U`, then `u` solves `u'' = F(ζ, u, u')` on any `V ⊆ φ(U)`. -/
private lemma isODE2SolutionOn_of_comp {F : ℂ → ℂ → ℂ → ℂ} {φ φ' g g₁ g₂ u : ℂ → ℂ}
    {U V : Set ℂ} (hU : IsOpen U) (hφ : ∀ x ∈ U, HasDerivAt φ (φ' x) x)
    (hφ0 : ∀ x ∈ U, φ' x ≠ 0) (hg : ∀ x ∈ U, HasDerivAt g (g₁ x) x)
    (hg₁ : ∀ x ∈ U, HasDerivAt (fun y => g₁ y / φ' y) (g₂ x) x)
    (hug : ∀ x ∈ U, u (φ x) = g x) (hcover : V ⊆ φ '' U)
    (hF : ∀ x ∈ U, g₂ x / φ' x = F (φ x) (g x) (g₁ x / φ' x)) :
    IsODE2SolutionOn F u V := by
  have h1 : ∀ x ∈ U, HasDerivAt u (g₁ x / φ' x) (φ x) := fun x hx =>
    hasDerivAt_of_comp hU hφ hφ0 hx (hg x hx) hug
  have h2 : ∀ x ∈ U, deriv u (φ x) = g₁ x / φ' x := fun x hx => (h1 x hx).deriv
  refine ⟨fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hcover hζ
    exact (h1 x hx).differentiableAt
  · obtain ⟨x, hx, rfl⟩ := hcover hζ
    rw [hug x hx, h2 x hx, ← hF x hx]
    exact hasDerivAt_of_comp hU hφ hφ0 hx (hg₁ x hx) h2

/-- The nonvanishing facts used in the quadratic transformation of `PVI`: for `s² = z`,
`s ≠ ±1` and `w` a solution of `PVI` on `U`, at `z ∈ U` the quantities `s`, `1 ± s`, `w`,
`w - 1`, `w - z`, `(1 + s)² w`, `z` and `z - 1` are nonzero. -/
private lemma quadratic_ne_zero {α β γ δ : ℂ} {w s : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α β γ δ w U) (hs : ∀ z ∈ U, s z ^ 2 = z) (hs1 : ∀ z ∈ U, s z ≠ -1)
    (hs1' : ∀ z ∈ U, s z ≠ 1) {z : ℂ} (hz : z ∈ U) :
    s z ≠ 0 ∧ 1 + s z ≠ 0 ∧ s z + 1 ≠ 0 ∧ 1 - s z ≠ 0 ∧ s z - 1 ≠ 0 ∧ w z ≠ 0 ∧
      w z - 1 ≠ 0 ∧ w z - z ≠ 0 ∧ -w z + z ≠ 0 ∧ (1 + s z) ^ 2 * w z ≠ 0 ∧ z ≠ 0 ∧
      z - 1 ≠ 0 := by
  have h1s : 1 + s z ≠ 0 := fun h' => hs1 z hz (by linear_combination h')
  have h2 : w z - z ≠ 0 := sub_ne_zero.mpr (h.w_ne_self z hz)
  exact ⟨fun h' => h.ne_zero z hz (by rw [← hs z hz, h', zero_pow two_ne_zero]), h1s,
    fun h' => hs1 z hz (by linear_combination h'),
    fun h' => hs1' z hz (by linear_combination -h'),
    fun h' => hs1' z hz (by linear_combination h'), h.w_ne_zero z hz,
    sub_ne_zero.mpr (h.w_ne_one z hz), h2, fun h' => h2 (by linear_combination -h'),
    mul_ne_zero (pow_ne_zero 2 h1s) (h.w_ne_zero z hz), h.ne_zero z hz,
    sub_ne_zero.mpr (h.ne_one z hz)⟩

/-- The derivative of the map `z ↦ ((1 - s)/(1 + s))²` of the quadratic transformation of
`PVI`, for `s² = z` and `s' = 1/(2s)`. -/
private lemma hasDerivAt_quadratic_map {α β γ δ : ℂ} {w s : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α β γ δ w U) (hs : ∀ z ∈ U, s z ^ 2 = z)
    (hs' : ∀ z ∈ U, HasDerivAt s (1 / (2 * s z)) z) (hs1 : ∀ z ∈ U, s z ≠ -1)
    (hs1' : ∀ z ∈ U, s z ≠ 1) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun z => ((1 - s z) / (1 + s z)) ^ 2)
      (-(2 * (1 - s z)) / (s z * (1 + s z) ^ 3)) z := by
  have hS := hs' z hz
  obtain ⟨hS0, h1s, h1s', h1ms, hSm1, h0, h1, h2, h2', hD, hz0, hz1⟩ :=
    quadratic_ne_zero h hs hs1 hs1' hz
  have hsq : z = s z ^ 2 := (hs z hz).symm
  have hc := ((((hS).const_sub 1).div ((hS).const_add 1) h1s)).pow 2
  convert hc using 1
  simp only [
      Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize deriv w z = b
  generalize w z = a at h0 h1 h2 h2' hD ⊢
  generalize s z = S at hS0 h1s h1s' h1ms hSm1 hsq hD ⊢
  subst hsq
  field_simp
  set_option maxRecDepth 100000 in ring

/-- The derivative `g₁` of `g = (1 - w)(w - z)/((1 + s)²w)` in the quadratic transformation of
`PVI`, written as a rational function of `s`, `w` and `w'`. -/
private def quadraticG₁ (w s : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((((((s z * deriv w z) * (s z + 1)) * (((w z * (1 - w z)) - (w z * (w z - z))) - ((1 - w z) * (w z
  - z)))) - (((s z * w z) * (1 - w z)) * (s z + 1))) - ((w z * (1 - w z)) * (w z - z))) / ((s z * (w
  z ^ 2)) * ((s z + 1) ^ 3)))

/-- The derivative `g₂` of `g₁/φ'` in the quadratic transformation of `PVI`, with
`φ = ((1 - s)/(1 + s))²`, written as a rational function of `s`, `w` and `w'`. -/
private def quadraticG₂ (α γ : ℂ) (w s : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((((((((s z ^ 2) * (s z - 1)) * (s z + 1)) * (((w z * (1 - w z)) - (w z * (w z - z))) - ((1 - w
  z) * (w z - z)))) * (((((((((2 * α) * (w z ^ 2)) * ((w z - 1) ^ 2)) * ((w z - z) ^ 2)) - ((((2 *
  α) * z) * ((w z - 1) ^ 2)) * ((w z - z) ^ 2))) + ((((2 * γ) * (w z ^ 2)) * ((w z - z) ^ 2)) * (z -
  1))) + ((((deriv w z ^ 2) * (z ^ 2)) * ((z - 1) ^ 2)) * (((w z * (w z - 1)) + (w z * (w z - z))) +
  ((w z - 1) * (w z - z))))) - ((((((2 * deriv w z) * w z) * z) * (w z - 1)) * (z - 1)) * (((z * (w
  z - z)) + (z * (z - 1))) + ((w z - z) * (z - 1))))) + (((((w z ^ 2) * z) * (1 - (2 * γ))) * ((w z
  - 1) ^ 2)) * (z - 1)))) + ((((((((2 * s z) * deriv w z) * (z ^ 2)) * (s z - 1)) * (w z - 1)) * (w
  z - z)) * ((z - 1) ^ 2)) * ((((((((-2) * s z) * deriv w z) * (s z + 1)) * (((w z * (1 - w z)) - (w
  z * (w z - z))) - ((1 - w z) * (w z - z)))) + ((((2 * s z) * w z) * (1 - w z)) * (s z + 1))) +
  (((2 * w z) * (1 - w z)) * (w z - z))) + (w z * ((((((((((-2) * s z) * deriv w z) * w z) * (s z +
  1)) + ((s z * w z) * (s z + 1))) - ((s z * (1 - w z)) * (s z + 1))) - (w z * (1 - w z))) + (w z *
  (w z - z))) - ((1 - w z) * (w z - z))))))) + ((((((((2 * s z) * w z) * (z ^ 2)) * (s z - 1)) * (w
  z - 1)) * (w z - z)) * ((z - 1) ^ 2)) * (((s z * deriv w z) * (s z + 1)) + (w z * (1 - w z))))) +
  (((((w z * (z ^ 2)) * (w z - 1)) * (w z - z)) * ((z - 1) ^ 2)) * (((((((-s z) * deriv w z) * (s z
  + 1)) * (((w z * (1 - w z)) - (w z * (w z - z))) - ((1 - w z) * (w z - z)))) + (((s z * w z) * (1
  - w z)) * (s z + 1))) + ((w z * (1 - w z)) * (w z - z))) + ((s z - 1) * (((((s z * deriv w z) *
  (((w z * (1 - w z)) - (w z * (w z - z))) - ((1 - w z) * (w z - z)))) - ((s z * w z) * (1 - w z)))
  + ((deriv w z * (s z + 1)) * (((w z * (1 - w z)) - (w z * (w z - z))) - ((1 - w z) * (w z - z)))))
  - ((w z * (1 - w z)) * (s z + 1))))))) / ((((((((-4) * s z) * (w z ^ 3)) * (z ^ 2)) * ((s z - 1) ^
  2)) * ((-w z) + z)) * (w z - 1)) * ((z - 1) ^ 2)))

/-- In the quadratic transformation of `PVI`, `g = (1 - w)(w - z)/((1 + s)²w)` has
derivative `quadraticG₁`. -/
private lemma hasDerivAt_quadratic_g {α γ : ℂ} {w s : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α (-α) γ (1 / 2 - γ) w U)
    (hs : ∀ z ∈ U, s z ^ 2 = z) (hs' : ∀ z ∈ U, HasDerivAt s (1 / (2 * s z)) z)
    (hs1 : ∀ z ∈ U, s z ≠ -1) (hs1' : ∀ z ∈ U, s z ≠ 1) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun z => (1 - w z) * (w z - z) / ((1 + s z) ^ 2 * w z)) (quadraticG₁ w s z) z := by
  have hS := hs' z hz
  have hw := h.ode.hasDerivAt hz
  have hv := h.ode.hasDerivAt_deriv z hz
  have hid := hasDerivAt_id z
  obtain ⟨hS0, h1s, h1s', h1ms, hSm1, h0, h1, h2, h2', hD, hz0, hz1⟩ :=
    quadratic_ne_zero h hs hs1 hs1' hz
  have hsq : z = s z ^ 2 := (hs z hz).symm
  have hc := ((((hw).const_sub 1).mul ((hw).sub (hid))).div ((((hS).const_add 1).pow 2).mul (hw))
      (mul_ne_zero (pow_ne_zero 2 h1s) h0))
  convert hc using 1
  · funext x; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
        Pi.div_apply, id]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      id, Nat.cast_ofNat, Nat.reduceSub, pow_one, quadraticG₁]
  generalize deriv w z = b
  generalize w z = a at h0 h1 h2 h2' hD ⊢
  generalize s z = S at hS0 h1s h1s' h1ms hSm1 hsq hD ⊢
  subst hsq
  field_simp
  set_option maxRecDepth 100000 in ring

/-- In the quadratic transformation of `PVI`, `g₁/φ'` has derivative `quadraticG₂`. -/
private lemma hasDerivAt_quadratic_g₁_div {α γ : ℂ} {w s : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α (-α) γ (1 / 2 - γ) w U)
    (hs : ∀ z ∈ U, s z ^ 2 = z) (hs' : ∀ z ∈ U, HasDerivAt s (1 / (2 * s z)) z)
    (hs1 : ∀ z ∈ U, s z ≠ -1) (hs1' : ∀ z ∈ U, s z ≠ 1) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun z => quadraticG₁ w s z / (-(2 * (1 - s z)) / (s z * (1 + s z) ^ 3)))
      (quadraticG₂ α γ w s z) z := by
  have hS := hs' z hz
  have hw := h.ode.hasDerivAt hz
  have hv := h.ode.hasDerivAt_deriv z hz
  have hid := hasDerivAt_id z
  obtain ⟨hS0, h1s, h1s', h1ms, hSm1, h0, h1, h2, h2', hD, hz0, hz1⟩ :=
    quadratic_ne_zero h hs hs1 hs1' hz
  have hsq : z = s z ^ 2 := (hs z hz).symm
  have hc := (((((((((hS).mul (hv)).mul ((hS).add_const 1)).mul ((((hw).mul ((hw).const_sub
      1)).sub ((hw).mul ((hw).sub (hid)))).sub (((hw).const_sub 1).mul ((hw).sub (hid))))).sub
      ((((hS).mul (hw)).mul ((hw).const_sub 1)).mul ((hS).add_const 1))).sub (((hw).mul
      ((hw).const_sub 1)).mul ((hw).sub (hid)))).div (((hS).mul ((hw).pow 2)).mul
      (((hS).add_const 1).pow 3)) (mul_ne_zero (mul_ne_zero hS0 (pow_ne_zero 2 h0)) (pow_ne_zero
      3 h1s')))).div ((((((hS).const_sub 1).const_mul 2).neg).div ((hS).mul (((hS).const_add
      1).pow 3)) (mul_ne_zero hS0 (pow_ne_zero 3 h1s)))) (div_ne_zero (neg_ne_zero.mpr
      (mul_ne_zero (by norm_num) h1ms)) (mul_ne_zero hS0 (pow_ne_zero 3 h1s))))
  convert hc using 1
  · funext x; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
        Pi.div_apply, id, quadraticG₁]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
      Pi.div_apply, id, Nat.cast_ofNat, Nat.reduceSub, pow_one, painleveVIRhs,
      quadraticG₂]
  generalize deriv w z = b
  generalize w z = a at h0 h1 h2 h2' hD ⊢
  generalize s z = S at hS0 h1s h1s' h1ms hSm1 hsq hD ⊢
  subst hsq
  field_simp
  set_option maxRecDepth 100000 in ring

/-- In the quadratic transformation of `PVI`, `g₂/φ'` is the right-hand side of
`PVI(4α, -4γ, 0, 1/2)` at `(φ, g, g₁/φ')`. -/
private lemma quadratic_rhs_eq {α γ : ℂ} {w s u : ℂ → ℂ} {U V : Set ℂ}
    (h : IsPainleveVIOn α (-α) γ (1 / 2 - γ) w U)
    (hs : ∀ z ∈ U, s z ^ 2 = z) (hs1 : ∀ z ∈ U, s z ≠ -1) (hs1' : ∀ z ∈ U, s z ≠ 1)
    (hmaps : ∀ z ∈ U, ((1 - s z) / (1 + s z)) ^ 2 ∈ V)
    (hu : ∀ z ∈ U, u (((1 - s z) / (1 + s z)) ^ 2) =
      (1 - w z) * (w z - z) / ((1 + s z) ^ 2 * w z))
    (hu0 : ∀ ζ ∈ V, u ζ ≠ 0 ∧ u ζ ≠ 1 ∧ u ζ ≠ ζ) {z : ℂ} (hz : z ∈ U) :
    quadraticG₂ α γ w s z / (-(2 * (1 - s z)) / (s z * (1 + s z) ^ 3)) =
      painleveVIRhs (4 * α) (-4 * γ) 0 (1 / 2) (((1 - s z) / (1 + s z)) ^ 2)
        ((1 - w z) * (w z - z) / ((1 + s z) ^ 2 * w z))
        (quadraticG₁ w s z / (-(2 * (1 - s z)) / (s z * (1 + s z) ^ 3))) := by
  obtain ⟨hS0, h1s, h1s', h1ms, hSm1, h0, h1, h2, h2', hD, hz0, hz1⟩ :=
    quadratic_ne_zero h hs hs1 hs1' hz
  have hsq : z = s z ^ 2 := (hs z hz).symm
  have hu' := hu0 _ (hmaps z hz)
  rw [hu z hz] at hu'
  have hU0 := hu'.1
  have hU1 := sub_ne_zero.mpr hu'.2.1
  have hUz := sub_ne_zero.mpr hu'.2.2
  have hZ0 : ((1 - s z) / (1 + s z)) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero h1ms h1s)
  have hZ1 : ((1 - s z) / (1 + s z)) ^ 2 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 2 h1s)]
    refine div_ne_zero ?_ (pow_ne_zero 2 h1s)
    intro h'
    apply hS0
    linear_combination (-1 / 4) * h'
  simp only [painleveVIRhs, quadraticG₁, quadraticG₂]
  generalize eZ : ((1 - s z) / (1 + s z)) ^ 2 = Z at hZ0 hZ1 hUz ⊢
  generalize eU : (1 - w z) * (w z - z) / ((1 + s z) ^ 2 * w z) = U0 at hU0 hU1 hUz ⊢
  generalize deriv w z = b
  generalize w z = a at h0 h1 h2 h2' hD eU ⊢
  generalize s z = S at hS0 h1s h1s' h1ms hSm1 hsq hD eU eZ ⊢
  subst hsq
  field_simp
  subst eU eZ
  field_simp
  ring

/-- DLMF 32.7.47, the quadratic transformation of `PVI`: for a solution `w` of `PVI` with
`α = -β`, `γ = 1/2 - δ`, and with `s = √z` (any function on `U` with `s² = z`,
`s' = 1/(2s)`, `s ≠ -1`), the function `u₁` of `ζ₁ = ((1-s)/(1+s))²` given by
`u₁(ζ₁) = (1-w)(w-z)/((1+s)²w)` solves `PVI(4α, -4γ, 0, 1/2)`. Formulated for any `u₁`
on an open `V` with these values, where every point of `V` is `ζ₁(z)` for some `z ∈ U` at
which `ζ₁` has nonzero derivative. -/
@[dlmf 32.7.E47]
theorem IsPainleveVIOn.quadratic {α γ : ℂ} {w s u : ℂ → ℂ} {U V : Set ℂ}
    (h : IsPainleveVIOn α (-α) γ (1 / 2 - γ) w U) (hU : IsOpen U)
    (hs : ∀ z ∈ U, s z ^ 2 = z) (hs' : ∀ z ∈ U, HasDerivAt s (1 / (2 * s z)) z)
    (hs1 : ∀ z ∈ U, s z ≠ -1) (hs1' : ∀ z ∈ U, s z ≠ 1)
    (hmaps : ∀ z ∈ U, ((1 - s z) / (1 + s z)) ^ 2 ∈ V)
    (hu : ∀ z ∈ U, u (((1 - s z) / (1 + s z)) ^ 2) =
      (1 - w z) * (w z - z) / ((1 + s z) ^ 2 * w z))
    (hcover : V ⊆ (fun z => ((1 - s z) / (1 + s z)) ^ 2) '' U)
    (hu0 : ∀ ζ ∈ V, u ζ ≠ 0 ∧ u ζ ≠ 1 ∧ u ζ ≠ ζ) :
    IsPainleveVIOn (4 * α) (-4 * γ) 0 (1 / 2) u V := by
  have hh : ∀ z ∈ U, HasDerivAt (fun z => ((1 - s z) / (1 + s z)) ^ 2) (((-(2 * (1 - s z))) / (s z
      * ((1 + s z) ^ 3)))) z := fun z hz => hasDerivAt_quadratic_map h hs hs' hs1 hs1' hz
  refine ⟨isODE2SolutionOn_of_comp hU (φ := fun z => ((1 - s z) / (1 + s z)) ^ 2)
      (φ' := fun z => ((-(2 * (1 - s z))) / (s z * ((1 + s z) ^ 3))))
      (g := fun z => (1 - w z) * (w z - z) / ((1 + s z) ^ 2 * w z))
      (g₁ := quadraticG₁ w s) (g₂ := quadraticG₂ α γ w s) hh (fun z hz => ?_)
      (fun z hz => hasDerivAt_quadratic_g h hs hs' hs1 hs1' hz)
      (fun z hz => hasDerivAt_quadratic_g₁_div h hs hs' hs1 hs1' hz) hu hcover
      (fun z hz => quadratic_rhs_eq h hs hs1 hs1' hmaps hu hu0 hz), fun ζ hζ => ?_, fun ζ hζ => ?_,
      fun ζ hζ => (hu0 ζ hζ).1, fun ζ hζ => (hu0 ζ hζ).2.1, fun ζ hζ => (hu0 ζ hζ).2.2⟩
  · have hS0 : s z ≠ 0 := fun h' => h.ne_zero z hz (by rw [← hs z hz, h', zero_pow two_ne_zero])
    have h1s : 1 + s z ≠ 0 := fun h' => hs1 z hz (by linear_combination h')
    have h1ms : 1 - s z ≠ 0 := fun h' => hs1' z hz (by linear_combination -h')
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero h1ms))
      (mul_ne_zero hS0 (pow_ne_zero 3 h1s))
  · obtain ⟨z, hz, rfl⟩ := hcover hζ
    have h1s : 1 + s z ≠ 0 := fun h' => hs1 z hz (by linear_combination h')
    have h1ms : 1 - s z ≠ 0 := fun h' => hs1' z hz (by linear_combination -h')
    exact pow_ne_zero 2 (div_ne_zero h1ms h1s)
  · obtain ⟨z, hz, rfl⟩ := hcover hζ
    have h1s : 1 + s z ≠ 0 := fun h' => hs1 z hz (by linear_combination h')
    intro h'
    beta_reduce at h'
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 h1s)] at h'
    have : s z = 0 := by linear_combination (-1 / 4) * h'
    exact h.ne_zero z hz (by rw [← hs z hz, this]; ring)

/-- DLMF 32.7.48, the quartic transformation of `PVI`: for a solution `w` of `PVI` with
`α = -β = γ = 1/2 - δ`, the function `u₂(z) = (w² - z)²/(4w(w-1)(w-z))` solves
`PVI(16α, 0, 0, 1/2)` (with `ζ₂ = z`), where `u₂ ∉ {0, 1, z}`. -/
@[dlmf 32.7.E48]
theorem IsPainleveVIOn.quartic {α : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α (-α) α (1 / 2 - α) w U) (hU : IsOpen U)
    (hu : ∀ z ∈ U, (w z ^ 2 - z) ^ 2 / (4 * w z * (w z - 1) * (w z - z)) ≠ 0 ∧
      (w z ^ 2 - z) ^ 2 / (4 * w z * (w z - 1) * (w z - z)) ≠ 1 ∧
      (w z ^ 2 - z) ^ 2 / (4 * w z * (w z - 1) * (w z - z)) ≠ z) :
    IsPainleveVIOn (16 * α) 0 0 (1 / 2)
      (fun z => (w z ^ 2 - z) ^ 2 / (4 * w z * (w z - 1) * (w z - z))) U := by
  refine ⟨?_, h.ne_zero, h.ne_one, fun z hz => (hu z hz).1, fun z hz => (hu z hz).2.1,
    fun z hz => (hu z hz).2.2⟩
  refine isODE2SolutionOn_of_hasDerivAt hU (v := fun z => ((2 * ((((((4 * w z) * (w z - 1)) * (w z
      - z))) * (((((2 * deriv w z) * w z) * ((w z ^ 2) - z)) - (w z ^ 2)) + z)) - ((2 * ((((w z ^
      2) - z) ^ 2))) * ((deriv w z * (((w z * (w z - 1)) + (w z * (w z - z))) + ((w z - 1) * (w z -
      z)))) - (w z * (w z - 1)))))) / (((((4 * w z) * (w z - 1)) * (w z - z))) ^ 2))) (fun z hz =>
      ?_) (fun z hz => ?_)
  · have hw := h.ode.hasDerivAt hz
    have hv := h.ode.hasDerivAt_deriv z hz
    have hid := hasDerivAt_id z
    have h0 := h.w_ne_zero z hz
    have h1 : w z - 1 ≠ 0 := sub_ne_zero.mpr (h.w_ne_one z hz)
    have h2 : w z - z ≠ 0 := sub_ne_zero.mpr (h.w_ne_self z hz)
    have hz0 := h.ne_zero z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one z hz)
    have hD : 4 * w z * (w z - 1) * (w z - z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0) h1) h2
    have hn : (w z ^ 2 - z) ^ 2 ≠ 0 := fun h' => (hu z hz).1 (by rw [h', zero_div])
    have hm1 : (w z ^ 2 - z) ^ 2 - 4 * w z * (w z - 1) * (w z - z) ≠ 0 := fun h' =>
      (hu z hz).2.1 (by rw [div_eq_one_iff_eq hD]; linear_combination h')
    have hm2 : (w z ^ 2 - z) ^ 2 - z * (4 * w z * (w z - 1) * (w z - z)) ≠ 0 := fun h' =>
      (hu z hz).2.2 (by rw [div_eq_iff hD]; linear_combination h')
    have hE0 := (((hw).pow 2).sub (hid)).pow 2
    have hE1 := (((hw).const_mul 4).mul ((hw).sub_const 1)).mul ((hw).sub (hid))
    have hc := ((hE0).div (hE1) hD)
    convert hc using 1
    · funext x; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
          Pi.div_apply, id]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
        id, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    generalize deriv w z = b
    generalize w z = a at h0 h1 h2 hD hn hm1 hm2 ⊢
    generalize eM1 : (a ^ 2 - z) ^ 2 - 4 * a * (a - 1) * (a - z) = M1 at hm1 ⊢
    generalize eM2 : (a ^ 2 - z) ^ 2 - z * (4 * a * (a - 1) * (a - z)) = M2 at hm2 ⊢
    generalize eN : (a ^ 2 - z) ^ 2 = NN at hn ⊢
    generalize eD : 4 * a * (a - 1) * (a - z) = DD at hD ⊢
    field_simp
    subst eM1 eM2 eN eD
    set_option maxRecDepth 100000 in ring
  · have hw := h.ode.hasDerivAt hz
    have hv := h.ode.hasDerivAt_deriv z hz
    have hid := hasDerivAt_id z
    have h0 := h.w_ne_zero z hz
    have h1 : w z - 1 ≠ 0 := sub_ne_zero.mpr (h.w_ne_one z hz)
    have h2 : w z - z ≠ 0 := sub_ne_zero.mpr (h.w_ne_self z hz)
    have hz0 := h.ne_zero z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one z hz)
    have hD : 4 * w z * (w z - 1) * (w z - z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0) h1) h2
    have hn : (w z ^ 2 - z) ^ 2 ≠ 0 := fun h' => (hu z hz).1 (by rw [h', zero_div])
    have hm1 : (w z ^ 2 - z) ^ 2 - 4 * w z * (w z - 1) * (w z - z) ≠ 0 := fun h' =>
      (hu z hz).2.1 (by rw [div_eq_one_iff_eq hD]; linear_combination h')
    have hm2 : (w z ^ 2 - z) ^ 2 - z * (4 * w z * (w z - 1) * (w z - z)) ≠ 0 := fun h' =>
      (hu z hz).2.2 (by rw [div_eq_iff hD]; linear_combination h')
    have hE0 := (((hw).pow 2).sub (hid)).pow 2
    have hE1 := (((hw).const_mul 4).mul ((hw).sub_const 1)).mul ((hw).sub (hid))
    have hc := (((((hE1).mul ((((((hv).const_mul 2).mul (hw)).mul (((hw).pow 2).sub (hid))).sub
        ((hw).pow 2)).add (hid))).sub (((hE0).const_mul 2).mul (((hv).mul ((((hw).mul
        ((hw).sub_const 1)).add ((hw).mul ((hw).sub (hid)))).add (((hw).sub_const 1).mul ((hw).sub
        (hid))))).sub ((hw).mul ((hw).sub_const 1))))).const_mul 2).div ((hE1).pow 2) (pow_ne_zero
        2 hD))
    convert hc using 1
    · funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
          Pi.div_apply, id]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
        id, Nat.cast_ofNat, Nat.reduceSub, pow_one, painleveVIRhs]
    generalize deriv w z = b
    generalize w z = a at h0 h1 h2 hD hn hm1 hm2 ⊢
    rw [show (a ^ 2 - z) ^ 2 / (4 * a * (a - 1) * (a - z)) - 1 = ((a ^ 2 - z) ^ 2 - 4 * a * (a
        - 1) * (a - z)) / (4 * a * (a - 1) * (a - z)) by field_simp]
    rw [show (a ^ 2 - z) ^ 2 / (4 * a * (a - 1) * (a - z)) - z = ((a ^ 2 - z) ^ 2 - z * (4 * a
        * (a - 1) * (a - z))) / (4 * a * (a - 1) * (a - z)) by field_simp]
    generalize eM1 : (a ^ 2 - z) ^ 2 - 4 * a * (a - 1) * (a - z) = M1 at hm1 ⊢
    generalize eM2 : (a ^ 2 - z) ^ 2 - z * (4 * a * (a - 1) * (a - z)) = M2 at hm2 ⊢
    generalize eN : (a ^ 2 - z) ^ 2 = NN at hn ⊢
    generalize eD : 4 * a * (a - 1) * (a - z) = DD at hD ⊢
    field_simp
    subst eM1 eM2 eN eD
    set_option maxRecDepth 100000 in ring

/-- The nonvanishing facts used in the quartic-root transformation of `PVI`: for `q⁴ = z`,
`p² = w`, `q ≠ -1`, `p ≠ q`, `(1 - q)³ q / ((1 + q)⁵ z) ≠ 0` and `w` a solution of `PVI` on
`U`, at `z ∈ U` the quantities `z`, `q`, `1 ± q`, `p`, `p - q`, `w`, `w - 1`, `w - z` and
`z - 1` are nonzero. -/
private lemma quarticRoot_ne_zero {α β γ δ : ℂ} {w q p : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α β γ δ w U) (hq : ∀ z ∈ U, q z ^ 4 = z) (hp : ∀ z ∈ U, p z ^ 2 = w z)
    (hq1 : ∀ z ∈ U, q z ≠ -1) (hpq : ∀ z ∈ U, p z ≠ q z)
    (hderiv : ∀ z ∈ U, (1 - q z) ^ 3 * q z / ((1 + q z) ^ 5 * z) ≠ 0) {z : ℂ} (hz : z ∈ U) :
    z ≠ 0 ∧ q z ≠ 0 ∧ 1 + q z ≠ 0 ∧ 1 - q z ≠ 0 ∧ q z + 1 ≠ 0 ∧ q z - 1 ≠ 0 ∧ p z ≠ 0 ∧
      p z - q z ≠ 0 ∧ w z ≠ 0 ∧ w z - 1 ≠ 0 ∧ w z - z ≠ 0 ∧ -w z + z ≠ 0 ∧ z - 1 ≠ 0 := by
  have hz0 := h.ne_zero z hz
  have h1mq : 1 - q z ≠ 0 := fun h' => hderiv z hz (by rw [h']; simp)
  have h2 : w z - z ≠ 0 := sub_ne_zero.mpr (h.w_ne_self z hz)
  exact ⟨hz0, fun h' => hz0 (by rw [← hq z hz, h']; ring),
    fun h' => hq1 z hz (by linear_combination h'), h1mq,
    fun h' => hq1 z hz (by linear_combination h'), fun h' => h1mq (by linear_combination -h'),
    fun h' => h.w_ne_zero z hz (by rw [← hp z hz, h']; ring), sub_ne_zero.mpr (hpq z hz),
    h.w_ne_zero z hz, sub_ne_zero.mpr (h.w_ne_one z hz), h2,
    fun h' => h2 (by linear_combination -h'), sub_ne_zero.mpr (h.ne_one z hz)⟩

/-- `((1 - q)/(1 + q))⁴ - 1 ≠ 0` in the quartic-root transformation of `PVI`: otherwise
`q(1 + q²) = 0`, which forces `z = q⁴ ∈ {0, 1}`. -/
private lemma quarticRoot_map_sub_one_ne_zero {α β γ δ : ℂ} {w q : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α β γ δ w U) (hq : ∀ z ∈ U, q z ^ 4 = z) (hq1 : ∀ z ∈ U, q z ≠ -1)
    {z : ℂ} (hz : z ∈ U) : ((1 - q z) / (1 + q z)) ^ 4 - 1 ≠ 0 := by
  have hz0 := h.ne_zero z hz
  have hQ0 : q z ≠ 0 := fun h' => hz0 (by rw [← hq z hz, h']; ring)
  have h1q : 1 + q z ≠ 0 := fun h' => hq1 z hz (by linear_combination h')
  rw [div_pow, div_sub_one (pow_ne_zero 4 h1q)]
  refine div_ne_zero ?_ (pow_ne_zero 4 h1q)
  have hq2 : 1 + q z ^ 2 ≠ 0 := fun h' => h.ne_one z hz (by
    rw [← hq z hz]
    linear_combination (q z ^ 2 - 1) * h')
  rw [show (1 - q z) ^ 4 - (1 + q z) ^ 4 = -8 * q z * (1 + q z ^ 2) by ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hQ0) hq2

/-- The derivative of the map `z ↦ ((1 - q)/(1 + q))⁴` of the quartic-root transformation of
`PVI`, for `q⁴ = z` and `q' = q/(4z)`. -/
private lemma hasDerivAt_quarticRoot_map {γ : ℂ} {w q p : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn 0 0 γ (1 / 2 - γ) w U)
    (hq : ∀ z ∈ U, q z ^ 4 = z) (hq' : ∀ z ∈ U, HasDerivAt q (q z / (4 * z)) z)
    (hp : ∀ z ∈ U, p z ^ 2 = w z) (hp' : ∀ z ∈ U, HasDerivAt p (deriv w z / (2 * p z)) z)
    (hq1 : ∀ z ∈ U, q z ≠ -1) (hpq : ∀ z ∈ U, p z ≠ q z)
    (hderiv : ∀ z ∈ U, (1 - q z) ^ 3 * q z / ((1 + q z) ^ 5 * z) ≠ 0) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun z => ((1 - q z) / (1 + q z)) ^ 4)
      (-(2 * (1 - q z) ^ 3 * q z) / ((1 + q z) ^ 5 * z)) z := by
  obtain ⟨hz0, hQ0, h1q, h1mq, hq1', hqm1, hP0, hPQ, h0, h1, h2, h2', hz1⟩ :=
    quarticRoot_ne_zero h hq hp hq1 hpq hderiv hz
  have hQ := hq' z hz
  have hP := hp' z hz
  have hw := h.ode.hasDerivAt hz
  have hv := h.ode.hasDerivAt_deriv z hz
  have hid := hasDerivAt_id z
  have hpw := hp z hz
  have hsq : z = q z ^ 4 := (hq z hz).symm
  have hc := ((((hQ).const_sub 1).div ((hQ).const_add 1) h1q)).pow 4
  convert hc using 1
  simp only [
      Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub]
  generalize deriv w z = b
  generalize w z = a at h0 h1 h2 h2' hpw ⊢
  generalize p z = P at hP0 hPQ hpw ⊢
  generalize q z = Q at hQ0 h1q hq1' h1mq hqm1 hPQ hsq ⊢
  subst hpw
  subst hsq
  field_simp
  set_option maxRecDepth 100000 in ring

/-- The derivative `g₁` of `g = ((1 - q)/(1 + q))²((p + q)/(p - q))²` in the quartic-root
transformation of `PVI`, written as a rational function of `q`, `p`, `w` and `w'`. -/
private def quarticRootG₁ (w q p : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((q z * (p z + q z)) * ((p z * ((((((-((1 - q z) ^ 2)) * (p z - q z)) * (p z + q z)) + ((((1 - q
  z) ^ 2) * (p z - q z)) * (q z + 1))) + ((((1 - q z) ^ 2) * (p z + q z)) * (q z + 1))) + ((((p z -
  q z) * (p z + q z)) * (q z - 1)) * (q z + 1)))) - ((((4 * deriv w z) * z) * ((1 - q z) ^ 2)) * (q
  z + 1)))) / ((((2 * p z) * z) * ((p z - q z) ^ 3)) * ((q z + 1) ^ 3)))

/-- The derivative `g₂` of `g₁/φ'` in the quartic-root transformation of `PVI`, with
`φ = ((1 - q)/(1 + q))⁴`, written as a rational function of `q`, `p`, `w` and `w'`. -/
private def quarticRootG₂ (γ : ℂ) (w q p : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((q z + 1) * ((((((((((p z ^ 2) * q z) * w z) * (w z - 1)) * (w z - z)) * (z - 1)) * (((((((((-(1
  - q z)) * (p z - q z)) * (p z + q z)) * (q z + 1)) * (((p z * ((((((2 * ((1 - q z) ^ 2)) * (p z +
  q z)) - (((p z - q z) * (p z + q z)) * (q z - 1))) + (((p z - q z) * (p z + q z)) * (q z + 1))) +
  (((3 * (p z - q z)) * (q z - 1)) * (q z + 1))) + (((p z + q z) * (q z - 1)) * (q z + 1)))) - (((4
  * deriv w z) * z) * ((1 - q z) ^ 2))) - ((((8 * deriv w z) * z) * (q z - 1)) * (q z + 1)))) -
  ((((2 * (1 - q z)) * (p z - q z)) * (p z + q z)) * ((p z * ((((((-((1 - q z) ^ 2)) * (p z - q z))
  * (p z + q z)) + ((((1 - q z) ^ 2) * (p z - q z)) * (q z + 1))) + ((((1 - q z) ^ 2) * (p z + q z))
  * (q z + 1))) + ((((p z - q z) * (p z + q z)) * (q z - 1)) * (q z + 1)))) - ((((4 * deriv w z) *
  z) * ((1 - q z) ^ 2)) * (q z + 1))))) - ((((1 - q z) * (p z - q z)) * (q z + 1)) * ((p z *
  ((((((-((1 - q z) ^ 2)) * (p z - q z)) * (p z + q z)) + ((((1 - q z) ^ 2) * (p z - q z)) * (q z +
  1))) + ((((1 - q z) ^ 2) * (p z + q z)) * (q z + 1))) + ((((p z - q z) * (p z + q z)) * (q z - 1))
  * (q z + 1)))) - ((((4 * deriv w z) * z) * ((1 - q z) ^ 2)) * (q z + 1))))) - ((((3 * (1 - q z)) *
  (p z + q z)) * (q z + 1)) * ((p z * ((((((-((1 - q z) ^ 2)) * (p z - q z)) * (p z + q z)) + ((((1
  - q z) ^ 2) * (p z - q z)) * (q z + 1))) + ((((1 - q z) ^ 2) * (p z + q z)) * (q z + 1))) + ((((p
  z - q z) * (p z + q z)) * (q z - 1)) * (q z + 1)))) - ((((4 * deriv w z) * z) * ((1 - q z) ^ 2)) *
  (q z + 1))))) - ((((3 * (p z - q z)) * (p z + q z)) * (q z + 1)) * ((p z * ((((((-((1 - q z) ^ 2))
  * (p z - q z)) * (p z + q z)) + ((((1 - q z) ^ 2) * (p z - q z)) * (q z + 1))) + ((((1 - q z) ^ 2)
  * (p z + q z)) * (q z + 1))) + ((((p z - q z) * (p z + q z)) * (q z - 1)) * (q z + 1)))) - ((((4 *
  deriv w z) * z) * ((1 - q z) ^ 2)) * (q z + 1)))))) + (((((((((((16 * (p z ^ 2)) * deriv w z) * w
  z) * z) * ((1 - q z) ^ 3)) * (p z - q z)) * (p z + q z)) * ((q z + 1) ^ 2)) * (w z - 1)) * (w z -
  z)) * (z - 1))) + ((((((8 * (p z ^ 2)) * ((1 - q z) ^ 3)) * (p z - q z)) * (p z + q z)) * ((q z +
  1) ^ 2)) * ((((((deriv w z ^ 2) * (z ^ 2)) * (z - 1)) * (((w z * (w z - 1)) + (w z * (w z - z))) +
  ((w z - 1) * (w z - z)))) - (((((2 * deriv w z) * w z) * z) * (w z - 1)) * (((z * (w z - z)) + (z
  * (z - 1))) + ((w z - z) * (z - 1))))) + ((w z ^ 2) * (((2 * γ) * ((w z - z) ^ 2)) + ((z * (1 - (2
  * γ))) * ((w z - 1) ^ 2))))))) + (((((((((2 * deriv w z) * w z) * z) * (1 - q z)) * (q z + 1)) *
  (w z - 1)) * (w z - z)) * (z - 1)) * (((((((-p z) * (p z - q z)) * (p z + q z)) * (((((p z *
  ((((((-((1 - q z) ^ 2)) * (p z - q z)) - (((1 - q z) ^ 2) * (p z + q z))) + ((2 * ((1 - q z) ^ 2))
  * (q z + 1))) + (((p z - q z) * (q z - 1)) * (q z + 1))) + (((p z + q z) * (q z - 1)) * (q z +
  1)))) - ((((1 - q z) ^ 2) * (p z - q z)) * (p z + q z))) + ((((1 - q z) ^ 2) * (p z - q z)) * (q z
  + 1))) + ((((1 - q z) ^ 2) * (p z + q z)) * (q z + 1))) + ((((p z - q z) * (p z + q z)) * (q z -
  1)) * (q z + 1)))) - ((p z * (p z - q z)) * ((p z * ((((((-((1 - q z) ^ 2)) * (p z - q z)) * (p z
  + q z)) + ((((1 - q z) ^ 2) * (p z - q z)) * (q z + 1))) + ((((1 - q z) ^ 2) * (p z + q z)) * (q z
  + 1))) + ((((p z - q z) * (p z + q z)) * (q z - 1)) * (q z + 1)))) - ((((4 * deriv w z) * z) * ((1
  - q z) ^ 2)) * (q z + 1))))) + (((3 * p z) * (p z + q z)) * ((p z * ((((((-((1 - q z) ^ 2)) * (p z
  - q z)) * (p z + q z)) + ((((1 - q z) ^ 2) * (p z - q z)) * (q z + 1))) + ((((1 - q z) ^ 2) * (p z
  + q z)) * (q z + 1))) + ((((p z - q z) * (p z + q z)) * (q z - 1)) * (q z + 1)))) - ((((4 * deriv
  w z) * z) * ((1 - q z) ^ 2)) * (q z + 1))))) + (((p z - q z) * (p z + q z)) * ((p z * ((((((-((1 -
  q z) ^ 2)) * (p z - q z)) * (p z + q z)) + ((((1 - q z) ^ 2) * (p z - q z)) * (q z + 1))) + ((((1
  - q z) ^ 2) * (p z + q z)) * (q z + 1))) + ((((p z - q z) * (p z + q z)) * (q z - 1)) * (q z +
  1)))) - ((((4 * deriv w z) * z) * ((1 - q z) ^ 2)) * (q z + 1)))))))) / (((((((((-16) * (p z ^ 3))
  * w z) * z) * ((p z - q z) ^ 4)) * ((q z - 1) ^ 4)) * ((-w z) + z)) * (w z - 1)) * (z - 1)))

/-- In the quartic-root transformation of `PVI`, `g = ((1 - q)/(1 + q))²((p + q)/(p - q))²`
has derivative `quarticRootG₁`. -/
private lemma hasDerivAt_quarticRoot_g {γ : ℂ} {w q p : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn 0 0 γ (1 / 2 - γ) w U)
    (hq : ∀ z ∈ U, q z ^ 4 = z) (hq' : ∀ z ∈ U, HasDerivAt q (q z / (4 * z)) z)
    (hp : ∀ z ∈ U, p z ^ 2 = w z) (hp' : ∀ z ∈ U, HasDerivAt p (deriv w z / (2 * p z)) z)
    (hq1 : ∀ z ∈ U, q z ≠ -1) (hpq : ∀ z ∈ U, p z ≠ q z)
    (hderiv : ∀ z ∈ U, (1 - q z) ^ 3 * q z / ((1 + q z) ^ 5 * z) ≠ 0) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun z => ((1 - q z) / (1 + q z)) ^ 2 * ((p z + q z) / (p z - q z)) ^ 2)
      (quarticRootG₁ w q p z) z := by
  obtain ⟨hz0, hQ0, h1q, h1mq, hq1', hqm1, hP0, hPQ, h0, h1, h2, h2', hz1⟩ :=
    quarticRoot_ne_zero h hq hp hq1 hpq hderiv hz
  have hQ := hq' z hz
  have hP := hp' z hz
  have hw := h.ode.hasDerivAt hz
  have hv := h.ode.hasDerivAt_deriv z hz
  have hid := hasDerivAt_id z
  have hpw := hp z hz
  have hsq : z = q z ^ 4 := (hq z hz).symm
  have hc := (((((hQ).const_sub 1).div ((hQ).const_add 1) h1q)).pow 2).mul (((((hP).add (hQ)).div
      ((hP).sub (hQ)) hPQ)).pow 2)
  convert hc using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply,
      Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, quarticRootG₁]
  generalize deriv w z = b
  generalize w z = a at h0 h1 h2 h2' hpw ⊢
  generalize p z = P at hP0 hPQ hpw ⊢
  generalize q z = Q at hQ0 h1q hq1' h1mq hqm1 hPQ hsq ⊢
  subst hpw
  subst hsq
  field_simp
  set_option maxRecDepth 100000 in ring

/-- In the quartic-root transformation of `PVI`, `g₁/φ'` has derivative `quarticRootG₂`. -/
private lemma hasDerivAt_quarticRoot_g₁_div {γ : ℂ} {w q p : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn 0 0 γ (1 / 2 - γ) w U)
    (hq : ∀ z ∈ U, q z ^ 4 = z) (hq' : ∀ z ∈ U, HasDerivAt q (q z / (4 * z)) z)
    (hp : ∀ z ∈ U, p z ^ 2 = w z) (hp' : ∀ z ∈ U, HasDerivAt p (deriv w z / (2 * p z)) z)
    (hq1 : ∀ z ∈ U, q z ≠ -1) (hpq : ∀ z ∈ U, p z ≠ q z)
    (hderiv : ∀ z ∈ U, (1 - q z) ^ 3 * q z / ((1 + q z) ^ 5 * z) ≠ 0) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun z => quarticRootG₁ w q p z / (-(2 * (1 - q z) ^ 3 * q z) / ((1 + q z) ^ 5 * z)))
      (quarticRootG₂ γ w q p z) z := by
  obtain ⟨hz0, hQ0, h1q, h1mq, hq1', hqm1, hP0, hPQ, h0, h1, h2, h2', hz1⟩ :=
    quarticRoot_ne_zero h hq hp hq1 hpq hderiv hz
  have hQ := hq' z hz
  have hP := hp' z hz
  have hw := h.ode.hasDerivAt hz
  have hv := h.ode.hasDerivAt_deriv z hz
  have hid := hasDerivAt_id z
  have hpw := hp z hz
  have hsq : z = q z ^ 4 := (hq z hz).symm
  have hc := ((((((hQ).mul ((hP).add (hQ))).mul (((hP).mul (((((((((hQ).const_sub 1).pow
      2).neg).mul ((hP).sub (hQ))).mul ((hP).add (hQ))).add (((((hQ).const_sub 1).pow 2).mul
      ((hP).sub (hQ))).mul ((hQ).add_const 1))).add (((((hQ).const_sub 1).pow 2).mul ((hP).add
      (hQ))).mul ((hQ).add_const 1))).add (((((hP).sub (hQ)).mul ((hP).add (hQ))).mul
      ((hQ).sub_const 1)).mul ((hQ).add_const 1)))).sub (((((hv).const_mul 4).mul (hid)).mul
      (((hQ).const_sub 1).pow 2)).mul ((hQ).add_const 1)))).div (((((hP).const_mul 2).mul
      (hid)).mul (((hP).sub (hQ)).pow 3)).mul (((hQ).add_const 1).pow 3)) (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hP0) hz0) (pow_ne_zero 3 hPQ))
      (pow_ne_zero 3 hq1')))).div ((((((((hQ).const_sub 1).pow 3).const_mul 2).mul (hQ)).neg).div
      ((((hQ).const_add 1).pow 5).mul (hid)) (mul_ne_zero (pow_ne_zero 5 h1q) hz0))) (div_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h1mq)) hQ0))
      (mul_ne_zero (pow_ne_zero 5 h1q) hz0)))
  convert hc using 1
  · funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
        Pi.div_apply, id, quarticRootG₁]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
      Pi.div_apply, id, Nat.cast_ofNat, Nat.reduceSub, pow_one, painleveVIRhs,
      quarticRootG₂]
  generalize deriv w z = b
  generalize w z = a at h0 h1 h2 h2' hpw ⊢
  generalize p z = P at hP0 hPQ hpw ⊢
  generalize q z = Q at hQ0 h1q hq1' h1mq hqm1 hPQ hsq ⊢
  subst hpw
  subst hsq
  field_simp
  set_option maxRecDepth 100000 in ring

/-- In the quartic-root transformation of `PVI`, `g₂/φ'` is the right-hand side of
`PVI(0, 0, γ, 1/2 - γ)` at `(φ, g, g₁/φ')`. -/
private lemma quarticRoot_rhs_eq {γ : ℂ} {w q p u : ℂ → ℂ} {U V : Set ℂ}
    (h : IsPainleveVIOn 0 0 γ (1 / 2 - γ) w U)
    (hq : ∀ z ∈ U, q z ^ 4 = z) (hp : ∀ z ∈ U, p z ^ 2 = w z)
    (hq1 : ∀ z ∈ U, q z ≠ -1) (hpq : ∀ z ∈ U, p z ≠ q z)
    (hmaps : ∀ z ∈ U, ((1 - q z) / (1 + q z)) ^ 4 ∈ V)
    (hu : ∀ z ∈ U, u (((1 - q z) / (1 + q z)) ^ 4) =
      ((1 - q z) / (1 + q z)) ^ 2 * ((p z + q z) / (p z - q z)) ^ 2)
    (hderiv : ∀ z ∈ U, (1 - q z) ^ 3 * q z / ((1 + q z) ^ 5 * z) ≠ 0)
    (hu0 : ∀ ζ ∈ V, u ζ ≠ 0 ∧ u ζ ≠ 1 ∧ u ζ ≠ ζ) {z : ℂ} (hz : z ∈ U) :
    quarticRootG₂ γ w q p z / (-(2 * (1 - q z) ^ 3 * q z) / ((1 + q z) ^ 5 * z)) =
      painleveVIRhs 0 0 γ (1 / 2 - γ) (((1 - q z) / (1 + q z)) ^ 4)
        (((1 - q z) / (1 + q z)) ^ 2 * ((p z + q z) / (p z - q z)) ^ 2)
        (quarticRootG₁ w q p z / (-(2 * (1 - q z) ^ 3 * q z) / ((1 + q z) ^ 5 * z))) := by
  obtain ⟨hz0, hQ0, h1q, h1mq, hq1', hqm1, hP0, hPQ, h0, h1, h2, h2', hz1⟩ :=
    quarticRoot_ne_zero h hq hp hq1 hpq hderiv hz
  have hpw := hp z hz
  have hsq : z = q z ^ 4 := (hq z hz).symm
  have hu' := hu0 _ (hmaps z hz)
  rw [hu z hz] at hu'
  have hU0 := hu'.1
  have hU1 := sub_ne_zero.mpr hu'.2.1
  have hUz := sub_ne_zero.mpr hu'.2.2
  have hZ0 : ((1 - q z) / (1 + q z)) ^ 4 ≠ 0 := pow_ne_zero 4 (div_ne_zero h1mq h1q)
  have hZ1 := quarticRoot_map_sub_one_ne_zero h hq hq1 hz
  simp only [painleveVIRhs, quarticRootG₁, quarticRootG₂]
  generalize eZ : ((1 - q z) / (1 + q z)) ^ 4 = Z at hZ0 hZ1 hUz ⊢
  generalize eU : ((1 - q z) / (1 + q z)) ^ 2 * ((p z + q z) / (p z - q z)) ^ 2 =
      U0 at hU0 hU1 hUz ⊢
  generalize deriv w z = b
  generalize w z = a at h0 h1 h2 h2' hpw ⊢
  generalize p z = P at hP0 hPQ hpw eU ⊢
  generalize q z = Q at hQ0 h1q hq1' h1mq hqm1 hPQ hsq eU eZ ⊢
  subst hpw
  subst hsq
  field_simp
  subst eU eZ
  field_simp
  ring


/-- DLMF 32.7.49–32.7.50: for a solution `w` of `PVI` with `α = β = 0`, `γ = 1/2 - δ`,
with `q = z^{1/4}` and `p = √w` (any functions with `q⁴ = z`, `q' = q/(4z)`, `p² = w`,
`p' = w'/(2p)`), the function `u₃` of `ζ₃ = ((1-q)/(1+q))⁴` with
`u₃(ζ₃) = ((1-q)/(1+q))²((p+q)/(p-q))²` solves `PVI` with `α₃ = β₃`, `γ₃ = 1/2 - δ₃`.
Stronger than DLMF: the numerical check gives the parameters exactly,
`(α₃, β₃, γ₃, δ₃) = (0, 0, γ, 1/2 - γ)`. Formulated like `IsPainleveVIOn.quadratic`. -/
@[dlmf 32.7.E49, dlmf 32.7.E50]
theorem IsPainleveVIOn.quartic_root {γ : ℂ} {w q p u : ℂ → ℂ} {U V : Set ℂ}
    (h : IsPainleveVIOn 0 0 γ (1 / 2 - γ) w U) (hU : IsOpen U)
    (hq : ∀ z ∈ U, q z ^ 4 = z) (hq' : ∀ z ∈ U, HasDerivAt q (q z / (4 * z)) z)
    (hp : ∀ z ∈ U, p z ^ 2 = w z) (hp' : ∀ z ∈ U, HasDerivAt p (deriv w z / (2 * p z)) z)
    (hq1 : ∀ z ∈ U, q z ≠ -1) (hpq : ∀ z ∈ U, p z ≠ q z)
    (hmaps : ∀ z ∈ U, ((1 - q z) / (1 + q z)) ^ 4 ∈ V)
    (hu : ∀ z ∈ U, u (((1 - q z) / (1 + q z)) ^ 4) =
      ((1 - q z) / (1 + q z)) ^ 2 * ((p z + q z) / (p z - q z)) ^ 2)
    (hcover : V ⊆ (fun z => ((1 - q z) / (1 + q z)) ^ 4) '' U)
    (hderiv : ∀ z ∈ U, (1 - q z) ^ 3 * q z / ((1 + q z) ^ 5 * z) ≠ 0)
    (hu0 : ∀ ζ ∈ V, u ζ ≠ 0 ∧ u ζ ≠ 1 ∧ u ζ ≠ ζ) :
    IsPainleveVIOn 0 0 γ (1 / 2 - γ) u V := by
  have hh : ∀ z ∈ U, HasDerivAt (fun z => ((1 - q z) / (1 + q z)) ^ 4)
      (-(2 * (1 - q z) ^ 3 * q z) / ((1 + q z) ^ 5 * z)) z :=
    fun z hz => hasDerivAt_quarticRoot_map h hq hq' hp hp' hq1 hpq hderiv hz
  refine ⟨isODE2SolutionOn_of_comp hU (φ := fun z => ((1 - q z) / (1 + q z)) ^ 4)
      (φ' := fun z => ((-((2 * ((1 - q z) ^ 3)) * q z)) / (((1 + q z) ^ 5) * z)))
      (g := fun z => ((1 - q z) / (1 + q z)) ^ 2 * ((p z + q z) / (p z - q z)) ^ 2)
      (g₁ := quarticRootG₁ w q p) (g₂ := quarticRootG₂ γ w q p) hh (fun z hz => ?_)
      (fun z hz => hasDerivAt_quarticRoot_g h hq hq' hp hp' hq1 hpq hderiv hz)
      (fun z hz => hasDerivAt_quarticRoot_g₁_div h hq hq' hp hp' hq1 hpq hderiv hz) hu hcover
      (fun z hz => quarticRoot_rhs_eq h hq hp hq1 hpq hmaps hu hderiv hu0 hz), fun ζ hζ => ?_,
      fun ζ hζ => ?_, fun ζ hζ => (hu0 ζ hζ).1, fun ζ hζ => (hu0 ζ hζ).2.1,
      fun ζ hζ => (hu0 ζ hζ).2.2⟩
  · have hz0 := h.ne_zero z hz
    have hQ0 : q z ≠ 0 := fun h' => hz0 (by rw [← hq z hz, h']; ring)
    have h1q : 1 + q z ≠ 0 := fun h' => hq1 z hz (by linear_combination h')
    have h1mq : 1 - q z ≠ 0 := fun h' => hderiv z hz (by rw [h']; simp)
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 h1mq))
      hQ0)) (mul_ne_zero (pow_ne_zero 5 h1q) hz0)
  · obtain ⟨z, hz, rfl⟩ := hcover hζ
    have hz0 := h.ne_zero z hz
    have hQ0 : q z ≠ 0 := fun h' => hz0 (by rw [← hq z hz, h']; ring)
    have h1q : 1 + q z ≠ 0 := fun h' => hq1 z hz (by linear_combination h')
    have h1mq : 1 - q z ≠ 0 := fun h' => hderiv z hz (by rw [h']; simp)
    exact pow_ne_zero 4 (div_ne_zero h1mq h1q)
  · obtain ⟨z, hz, rfl⟩ := hcover hζ
    have hZ1 := quarticRoot_map_sub_one_ne_zero h hq hq1 hz
    beta_reduce
    exact fun h' => hZ1 (by rw [h', sub_self])

end DLMF.Painleve

end
