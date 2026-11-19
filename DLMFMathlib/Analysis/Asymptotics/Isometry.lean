/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.RCLike.Basic

/-!
# Asymptotic equivalence under isometries

`Isometry.isEquivalent_comp_iff` transports asymptotic equivalence through any
isometry fixing zero between normed additive commutative groups. Additivity of
the isometry is unnecessary: preservation of distances controls the difference
norm, and its value at zero controls the comparison norm.
`RCLike.isEquivalent_ofReal_iff` specializes the result to real scalars viewed in
a real or complex scalar field.
-/

public section

open Asymptotics Filter

/-- An isometric embedding fixing zero preserves and reflects asymptotic equivalence. -/
theorem Isometry.isEquivalent_comp_iff {α E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {φ : E → F}
    (hφ : Isometry φ) (hzero : φ 0 = 0) {l : Filter α} {f g : α → E} :
    (fun x => φ (f x)) ~[l] (fun x => φ (g x)) ↔ f ~[l] g := by
  have hsub (x : α) : ‖φ (f x) - φ (g x)‖ = ‖f x - g x‖ := by
    simpa only [dist_eq_norm] using hφ.dist_eq (f x) (g x)
  have hnorm (x : α) : ‖φ (g x)‖ = ‖g x‖ := by
    simpa only [hzero, dist_zero_right] using hφ.dist_eq (g x) 0
  simp only [IsEquivalent, isLittleO_iff, Pi.sub_apply, hsub, hnorm]

/-- Viewing real functions in a real or complex scalar field preserves their asymptotic ratio. -/
theorem RCLike.isEquivalent_ofReal_iff {K α : Type*} [RCLike K]
    {l : Filter α} {f g : α → ℝ} :
    (fun x => (f x : K)) ~[l] (fun x => (g x : K)) ↔ f ~[l] g :=
  (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] K).isometry.isEquivalent_comp_iff
    (map_zero (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] K))
