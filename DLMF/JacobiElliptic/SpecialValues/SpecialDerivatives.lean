/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.JacobiElliptic.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.JacobiElliptic.SpecialValues.ThetaValues
import DLMF.JacobiElliptic.Derivatives.ThetaWronskians
import DLMF.JacobiElliptic.PeriodsPolesZeros
import DLMF.JacobiElliptic.QuarterPeriodShifts
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.JacobiElliptic.Basic.Properties

/-!
# Derivatives of the Jacobian functions at the special points

The derivatives and residues of `sn, cn, dn, cd, sd, nd` at the special points of Table 22.5.1.

## Main results

* `jacobiSn_specialDerivs`, `jacobiCn_specialDerivs`, `jacobiDn_specialDerivs`: Table 22.5.1,
  rows `sn, cn, dn`.
* `jacobiCd_specialDerivs`, `jacobiSd_specialDerivs`, `jacobiNd_specialDerivs`: Table 22.5.1,
  rows `cd, sd, nd`.

-/

public section

open Complex DLMF.Elliptic Filter

open scoped Real Topology

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

/-! ### Derivatives and residues at the special points (helpers) -/

/-- At `p`, the function `f` has derivative `(c * g')`. -/
lemma hasDerivAt_of_add_eq_mul {f g : ℂ → ℂ} {c p g' : ℂ} (hfg : ∀ z, f (z + p) = c * g z)
    (hg : HasDerivAt g g' 0) : HasDerivAt f (c * g') p := by
  have hf : f = fun w => c * g (w - p) := funext fun w => by rw [← hfg, sub_add_cancel]
  rw [hf]
  have hg' : HasDerivAt g g' (p - p) := by rwa [sub_self]
  exact (hg'.comp_sub_const p p).const_mul c

/-- The map `(fun w => (w - p) * f w)` tends to `(𝓝 c)` along `(𝓝[≠] p)`. -/
lemma tendsto_sub_mul_of_add_eq_mul_inv {f s : ℂ → ℂ} {c p : ℂ}
    (hfs : ∀ z, f (z + p) = c * (1 / s z))
    (hs : HasDerivAt s 1 0) (hs0 : s 0 = 0) :
    Tendsto (fun w => (w - p) * f w) (𝓝[≠] p) (𝓝 c) := by
  have h1 := hs.tendsto_slope_zero
  simp only [zero_add, hs0, sub_zero, smul_eq_mul] at h1
  have h2 : Tendsto (fun t => t * (1 / s t)) (𝓝[≠] 0) (𝓝 1) := by
    have := h1.inv₀ one_ne_zero
    simp only [inv_one] at this
    refine this.congr fun t => ?_
    rw [mul_inv, inv_inv, one_div]
  have h3 : Tendsto (fun w => w - p) (𝓝[≠] p) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_sub_right p).tendsto p)
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using sub_ne_zero.mpr hw
  have h4 := (h2.comp h3).const_mul c
  rw [mul_one] at h4
  refine h4.congr fun w => ?_
  have := hfs (w - p)
  rw [sub_add_cancel] at this
  simp only [Function.comp_apply, this]
  ring

/-- Every letter `q ≠ s` is regular at `z = 0`: its theta function does not vanish at the theta
argument of `0`, for `k ∈ jacobiModulusDomain`. -/
theorem jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    {q : JacobiLetter} (hq : q ≠ .s) :
    jacobiLetterTheta q (jacobiThetaArgument 0 k) (jacobiTau k) ≠ 0 := by
  have : jacobiThetaArgument 0 k = 0 := by simp [jacobiThetaArgument]
  rw [this, jacobiLetterTheta_zero (jacobiTau_im_pos hk)]
  simp [hq]

/-- Table 22.5.1, row `sn`: the `z`-derivative of `sn(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiSn_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    HasDerivAt (fun w => jacobiSn w k) (1) (0) ∧
    HasDerivAt (fun w => jacobiSn w k) (0) (completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiSn w k) (0) (completeEllipticK k + I * completeEllipticKPrime k) ∧
    Tendsto (fun w => (w - (I * completeEllipticKPrime k)) * jacobiSn w k)
        (𝓝[≠] (I * completeEllipticKPrime k))
        (𝓝 (k⁻¹)) ∧
    HasDerivAt (fun w => jacobiSn w k) (-1) (2 * completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiSn w k) (-1)
        (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) ∧
    HasDerivAt (fun w => jacobiSn w k) (1) (2 * (I * completeEllipticKPrime k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiSn (z + (0)) k = 1 * jacobiSn z k :=
      fun z => by rw [add_zero, one_mul]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSn w k) hfg
      (hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiSn (z + (completeEllipticK k)) k = 1 * jacobiCd z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiSn_shift hk z).1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSn w k) hfg
      (hasDerivAt_jacobiCd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiSn (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        ((k)⁻¹) * jacobiDc z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiSn_shift hk z).2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSn w k) hfg
      (hasDerivAt_jacobiDc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiNc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiSn (z + (I * completeEllipticKPrime k)) k = ((k)⁻¹) * jacobiNs z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiSn_shift hk z).2.2.1]
    have hfs : ∀ z, jacobiSn (z + (I * completeEllipticKPrime k)) k = ((k)⁻¹) *
        (1 / jacobiSn z k) := by
      intro z; rw [hfg, jacobiNs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiSn w k) hfs
      ((hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk]))
      (by simp [jacobiSn_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiSn (z + (2 * completeEllipticK k)) k = -1 * jacobiSn z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiSn_shift hk z).2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSn w k) hfg
      (hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiSn
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        -1 * jacobiSn z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiSn_shift hk z).2.2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSn w k) hfg
      (hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiSn (z + (2 * (I * completeEllipticKPrime k))) k = 1 * jacobiSn z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiSn_shift hk z).2.2.2.2.2]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSn w k) hfg
      (hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk])

/-- Table 22.5.1, row `cn`: the `z`-derivative of `cn(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiCn_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    HasDerivAt (fun w => jacobiCn w k) (0) (0) ∧
    HasDerivAt (fun w => jacobiCn w k) (-jacobiComodulus k) (completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiCn w k) (0) (completeEllipticK k + I * completeEllipticKPrime k) ∧
    Tendsto (fun w => (w - (I * completeEllipticKPrime k)) * jacobiCn w k)
        (𝓝[≠] (I * completeEllipticKPrime k))
        (𝓝 (-I / k)) ∧
    HasDerivAt (fun w => jacobiCn w k) (0) (2 * completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiCn w k) (0)
        (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) ∧
    HasDerivAt (fun w => jacobiCn w k) (0) (2 * (I * completeEllipticKPrime k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiCn (z + (0)) k = 1 * jacobiCn z k :=
      fun z => by rw [add_zero, one_mul]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCn w k) hfg
      (hasDerivAt_jacobiCn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiCn (z + (completeEllipticK k)) k = (-jacobiComodulus k) * jacobiSd z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiCn_shift hk z).1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCn w k) hfg
      (hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiCn (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (-(I * jacobiComodulus k / k)) * jacobiNc z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiCn_shift hk z).2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCn w k) hfg
      (hasDerivAt_jacobiNc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiCn (z + (I * completeEllipticKPrime k)) k = (-(I / k)) * jacobiDs z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiCn_shift hk z).2.2.1]
    have hfs : ∀ z, jacobiCn (z + (I * completeEllipticKPrime k)) k = (-(I / k)) *
        (1 / jacobiSd z k) := by
      intro z; rw [hfg, jacobiDs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiCn w k) hfs
      ((hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk]))
      (by simp [jacobiSd_zero hk])
    convert h using 2
    ring
  · have hfg : ∀ z, jacobiCn (z + (2 * completeEllipticK k)) k = -1 * jacobiCn z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiCn_shift hk z).2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCn w k) hfg
      (hasDerivAt_jacobiCn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiCn
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        1 * jacobiCn z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiCn_shift hk z).2.2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCn w k) hfg
      (hasDerivAt_jacobiCn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiCn (z + (2 * (I * completeEllipticKPrime k))) k = -1 * jacobiCn z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiCn_shift hk z).2.2.2.2.2]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCn w k) hfg
      (hasDerivAt_jacobiCn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiDn_zero hk])

/-- Table 22.5.1, row `dn`: the `z`-derivative of `dn(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiDn_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    HasDerivAt (fun w => jacobiDn w k) (0) (0) ∧
    HasDerivAt (fun w => jacobiDn w k) (0) (completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiDn w k) (I * jacobiComodulus k)
        (completeEllipticK k + I * completeEllipticKPrime k) ∧
    Tendsto (fun w => (w - (I * completeEllipticKPrime k)) * jacobiDn w k)
        (𝓝[≠] (I * completeEllipticKPrime k))
        (𝓝 (-I)) ∧
    HasDerivAt (fun w => jacobiDn w k) (0) (2 * completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiDn w k) (0)
        (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) ∧
    HasDerivAt (fun w => jacobiDn w k) (0) (2 * (I * completeEllipticKPrime k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiDn (z + (0)) k = 1 * jacobiDn z k :=
      fun z => by rw [add_zero, one_mul]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDn w k) hfg
      (hasDerivAt_jacobiDn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiCn_zero hk])
  · have hfg : ∀ z, jacobiDn (z + (completeEllipticK k)) k = (jacobiComodulus k) * jacobiNd z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiDn_shift hk z).1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDn w k) hfg
      (hasDerivAt_jacobiNd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiSd_zero hk])
  · have hfg : ∀ z, jacobiDn (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (I * jacobiComodulus k) * jacobiSc z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiDn_shift hk z).2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDn w k) hfg
      (hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk])
  · have hfg : ∀ z, jacobiDn (z + (I * completeEllipticKPrime k)) k = (-I) * jacobiCs z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiDn_shift hk z).2.2.1]
    have hfs : ∀ z, jacobiDn (z + (I * completeEllipticKPrime k)) k = (-I) *
        (1 / jacobiSc z k) := by
      intro z; rw [hfg, jacobiCs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiDn w k) hfs
      ((hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk]))
      (by simp [jacobiSc_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiDn (z + (2 * completeEllipticK k)) k = 1 * jacobiDn z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiDn_shift hk z).2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDn w k) hfg
      (hasDerivAt_jacobiDn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiCn_zero hk])
  · have hfg : ∀ z, jacobiDn
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        -1 * jacobiDn z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiDn_shift hk z).2.2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDn w k) hfg
      (hasDerivAt_jacobiDn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiCn_zero hk])
  · have hfg : ∀ z, jacobiDn (z + (2 * (I * completeEllipticKPrime k))) k = -1 * jacobiDn z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiDn_shift hk z).2.2.2.2.2]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDn w k) hfg
      (hasDerivAt_jacobiDn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiCn_zero hk])

/-- Table 22.5.1, row `cd`: the `z`-derivative of `cd(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiCd_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    HasDerivAt (fun w => jacobiCd w k) (0) (0) ∧
    HasDerivAt (fun w => jacobiCd w k) (-1) (completeEllipticK k) ∧
    Tendsto (fun w => (w - (completeEllipticK k + I * completeEllipticKPrime k)) * jacobiCd w k)
        (𝓝[≠] (completeEllipticK k + I * completeEllipticKPrime k))
        (𝓝 (-k⁻¹)) ∧
    HasDerivAt (fun w => jacobiCd w k) (0) (I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiCd w k) (0) (2 * completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiCd w k) (0)
        (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) ∧
    HasDerivAt (fun w => jacobiCd w k) (0) (2 * (I * completeEllipticKPrime k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiCd (z + (0)) k = 1 * jacobiCd z k :=
      fun z => by rw [add_zero, one_mul]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCd w k) hfg
      (hasDerivAt_jacobiCd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiCd (z + (completeEllipticK k)) k = -1 * jacobiSn z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiCd_shift hk z).1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCd w k) hfg
      (hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiCd (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (-(k)⁻¹) * jacobiNs z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiCd_shift hk z).2.1]
    have hfs : ∀ z, jacobiCd (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (-(k)⁻¹) * (1 / jacobiSn z k) := by
      intro z; rw [hfg, jacobiNs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiCd w k) hfs
      ((hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk]))
      (by simp [jacobiSn_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiCd (z + (I * completeEllipticKPrime k)) k = ((k)⁻¹) * jacobiDc z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiCd_shift hk z).2.2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCd w k) hfg
      (hasDerivAt_jacobiDc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiNc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiCd (z + (2 * completeEllipticK k)) k = -1 * jacobiCd z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiCd_shift hk z).2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCd w k) hfg
      (hasDerivAt_jacobiCd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiCd
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        -1 * jacobiCd z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiCd_shift hk z).2.2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCd w k) hfg
      (hasDerivAt_jacobiCd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiCd (z + (2 * (I * completeEllipticKPrime k))) k = 1 * jacobiCd z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiCd_shift hk z).2.2.2.2.2]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCd w k) hfg
      (hasDerivAt_jacobiCd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSd_zero hk, jacobiNd_zero hk])

/-- Table 22.5.1, row `sd`: the `z`-derivative of `sd(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiSd_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    HasDerivAt (fun w => jacobiSd w k) (1) (0) ∧
    HasDerivAt (fun w => jacobiSd w k) (0) (completeEllipticK k) ∧
    Tendsto (fun w => (w - (completeEllipticK k + I * completeEllipticKPrime k)) * jacobiSd w k)
        (𝓝[≠] (completeEllipticK k + I * completeEllipticKPrime k))
        (𝓝 (-I / (k * jacobiComodulus k))) ∧
    HasDerivAt (fun w => jacobiSd w k) (0) (I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiSd w k) (-1) (2 * completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiSd w k) (1)
        (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) ∧
    HasDerivAt (fun w => jacobiSd w k) (-1) (2 * (I * completeEllipticKPrime k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiSd (z + (0)) k = 1 * jacobiSd z k :=
      fun z => by rw [add_zero, one_mul]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSd w k) hfg
      (hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiSd (z + (completeEllipticK k)) k = ((jacobiComodulus k)⁻¹) *
        jacobiCn z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiSd_shift hk z).1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSd w k) hfg
      (hasDerivAt_jacobiCn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiSd (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (-(I / (k * jacobiComodulus k))) * jacobiDs z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiSd_shift hk z).2.1]
    have hfs : ∀ z, jacobiSd (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (-(I / (k * jacobiComodulus k))) * (1 / jacobiSd z k) := by
      intro z; rw [hfg, jacobiDs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiSd w k) hfs
      ((hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk]))
      (by simp [jacobiSd_zero hk])
    convert h using 2
    ring
  · have hfg : ∀ z, jacobiSd (z + (I * completeEllipticKPrime k)) k = ((I / k)) * jacobiNc z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiSd_shift hk z).2.2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSd w k) hfg
      (hasDerivAt_jacobiNc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiSd (z + (2 * completeEllipticK k)) k = -1 * jacobiSd z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiSd_shift hk z).2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSd w k) hfg
      (hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiSd
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        1 * jacobiSd z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiSd_shift hk z).2.2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSd w k) hfg
      (hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiSd (z + (2 * (I * completeEllipticKPrime k))) k = -1 * jacobiSd z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiSd_shift hk z).2.2.2.2.2]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSd w k) hfg
      (hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk])

/-- Table 22.5.1, row `nd`: the `z`-derivative of `nd(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiNd_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    HasDerivAt (fun w => jacobiNd w k) (0) (0) ∧
    HasDerivAt (fun w => jacobiNd w k) (0) (completeEllipticK k) ∧
    Tendsto (fun w => (w - (completeEllipticK k + I * completeEllipticKPrime k)) * jacobiNd w k)
        (𝓝[≠] (completeEllipticK k + I * completeEllipticKPrime k))
        (𝓝 (-I / jacobiComodulus k)) ∧
    HasDerivAt (fun w => jacobiNd w k) (I) (I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiNd w k) (0) (2 * completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiNd w k) (0)
        (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) ∧
    HasDerivAt (fun w => jacobiNd w k) (0) (2 * (I * completeEllipticKPrime k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiNd (z + (0)) k = 1 * jacobiNd z k :=
      fun z => by rw [add_zero, one_mul]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNd w k) hfg
      (hasDerivAt_jacobiNd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiSd_zero hk])
  · have hfg : ∀ z, jacobiNd (z + (completeEllipticK k)) k = ((jacobiComodulus k)⁻¹) *
        jacobiDn z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiNd_shift hk z).1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNd w k) hfg
      (hasDerivAt_jacobiDn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiCn_zero hk])
  · have hfg : ∀ z, jacobiNd (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (-(I / jacobiComodulus k)) * jacobiCs z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiNd_shift hk z).2.1]
    have hfs : ∀ z, jacobiNd (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (-(I / jacobiComodulus k)) * (1 / jacobiSc z k) := by
      intro z; rw [hfg, jacobiCs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiNd w k) hfs
      ((hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk]))
      (by simp [jacobiSc_zero hk])
    convert h using 2
    ring
  · have hfg : ∀ z, jacobiNd (z + (I * completeEllipticKPrime k)) k = (I) * jacobiSc z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiNd_shift hk z).2.2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNd w k) hfg
      (hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk])
  · have hfg : ∀ z, jacobiNd (z + (2 * completeEllipticK k)) k = 1 * jacobiNd z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiNd_shift hk z).2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNd w k) hfg
      (hasDerivAt_jacobiNd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiSd_zero hk])
  · have hfg : ∀ z, jacobiNd
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        -1 * jacobiNd z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiNd_shift hk z).2.2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNd w k) hfg
      (hasDerivAt_jacobiNd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiSd_zero hk])
  · have hfg : ∀ z, jacobiNd (z + (2 * (I * completeEllipticKPrime k))) k = -1 * jacobiNd z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiNd_shift hk z).2.2.2.2.2]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNd w k) hfg
      (hasDerivAt_jacobiNd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiSd_zero hk])

end DLMF.JacobiElliptic
end
end
