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
import DLMF.JacobiElliptic.SpecialValues.SpecialDerivatives

/-!
# Jacobian elliptic derivatives and residues at special points

The derivatives and residues of Table 22.5.1: for each of the twelve Jacobian elliptic
functions, the `z`-derivative at the regular special points and the residue at the poles among
`z = 0, K, K + iK', iK'`, for `k ∈ jacobiModulusDomain`. The rows `sn, cn, dn, cd, sd, nd` live
in `DLMF.JacobiElliptic.SpecialValues.SpecialDerivatives`.

## Main results

* `jacobiDc_specialDerivs`, `jacobiNc_specialDerivs`, `jacobiSc_specialDerivs`,
  `jacobiNs_specialDerivs`, `jacobiDs_specialDerivs`, `jacobiCs_specialDerivs`: Table 22.5.1,
  rows `dc, nc, sc, ns, ds, cs`.

## Implementation notes

The entries are proved from the derivatives of Table 22.13.1 at `z = 0` and the shift
Table 22.4.3.

**Correction.** Table 22.5.1 prints `0, k` for `dc` at `z = K + iK'`; the derivative is `-k`
(from `dc(z) = ns(z + K)`, `ns(z + 2K) = -ns z` and `ns'(iK') = k`, and numerically), which is
the form stated in `jacobiDc_specialDerivs`.
-/

public section

open Complex DLMF.Elliptic Filter

open scoped Real Topology

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

/-- Table 22.5.1, row `dc`: the `z`-derivative of `dc(z, k)` at the regular
special points and the residue at the poles (proved). Corrected from the printed DLMF formula: the
printed derivative `k` of `dc` at `K + iK'` has the wrong sign; it is `-k` (numerical
differentiation and `dc' = (1 - k²) sc nc`, see the ledger). -/
@[dlmf 22.5.T1 "corrected: d dc/dz = -k at K + iK'"]
theorem jacobiDc_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    HasDerivAt (fun w => jacobiDc w k) (0) (0) ∧
    Tendsto (fun w => (w - (completeEllipticK k)) * jacobiDc w k) (𝓝[≠] (completeEllipticK k))
        (𝓝 (-1)) ∧
    HasDerivAt (fun w => jacobiDc w k) (-k) (completeEllipticK k + I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiDc w k) (0) (I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiDc w k) (0) (2 * completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiDc w k) (0)
        (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) ∧
    HasDerivAt (fun w => jacobiDc w k) (0) (2 * (I * completeEllipticKPrime k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiDc (z + (0)) k = 1 * jacobiDc z k :=
      fun z => by rw [add_zero, one_mul]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDc w k) hfg
      (hasDerivAt_jacobiDc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiNc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiDc (z + (completeEllipticK k)) k = -1 * jacobiNs z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiDc_shift hk z).1]
        ring
    have hfs : ∀ z, jacobiDc (z + (completeEllipticK k)) k = -1 * (1 / jacobiSn z k) := by
      intro z; rw [hfg, jacobiNs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiDc w k) hfs
      ((hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk]))
      (by simp [jacobiSn_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiDc (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (-k) * jacobiSn z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiDc_shift hk z).2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDc w k) hfg
      (hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiDc (z + (I * completeEllipticKPrime k)) k = (k) * jacobiCd z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiDc_shift hk z).2.2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDc w k) hfg
      (hasDerivAt_jacobiCd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiDc (z + (2 * completeEllipticK k)) k = -1 * jacobiDc z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiDc_shift hk z).2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDc w k) hfg
      (hasDerivAt_jacobiDc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiNc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiDc
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        -1 * jacobiDc z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiDc_shift hk z).2.2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDc w k) hfg
      (hasDerivAt_jacobiDc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiNc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiDc (z + (2 * (I * completeEllipticKPrime k))) k = 1 * jacobiDc z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiDc_shift hk z).2.2.2.2.2]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDc w k) hfg
      (hasDerivAt_jacobiDc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiNc_zero hk, jacobiSc_zero hk])

/-- Table 22.5.1, row `nc`: the `z`-derivative of `nc(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiNc_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    HasDerivAt (fun w => jacobiNc w k) (0) (0) ∧
    Tendsto (fun w => (w - (completeEllipticK k)) * jacobiNc w k) (𝓝[≠] (completeEllipticK k))
        (𝓝 (-1 / jacobiComodulus k)) ∧
    HasDerivAt (fun w => jacobiNc w k) (0) (completeEllipticK k + I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiNc w k) (I * k) (I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiNc w k) (0) (2 * completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiNc w k) (0)
        (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) ∧
    HasDerivAt (fun w => jacobiNc w k) (0) (2 * (I * completeEllipticKPrime k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiNc (z + (0)) k = 1 * jacobiNc z k :=
      fun z => by rw [add_zero, one_mul]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNc w k) hfg
      (hasDerivAt_jacobiNc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiNc (z + (completeEllipticK k)) k =
        (-(jacobiComodulus k)⁻¹) * jacobiDs z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiNc_shift hk z).1]
    have hfs : ∀ z, jacobiNc (z + (completeEllipticK k)) k =
        (-(jacobiComodulus k)⁻¹) * (1 / jacobiSd z k) := by
      intro z; rw [hfg, jacobiDs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiNc w k) hfs
      ((hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk]))
      (by simp [jacobiSd_zero hk])
    convert h using 2
    ring
  · have hfg : ∀ z, jacobiNc (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        ((I * k / jacobiComodulus k)) * jacobiCn z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiNc_shift hk z).2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNc w k) hfg
      (hasDerivAt_jacobiCn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiNc (z + (I * completeEllipticKPrime k)) k = (I * k) * jacobiSd z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiNc_shift hk z).2.2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNc w k) hfg
      (hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiNc (z + (2 * completeEllipticK k)) k = -1 * jacobiNc z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiNc_shift hk z).2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNc w k) hfg
      (hasDerivAt_jacobiNc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiNc
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        1 * jacobiNc z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiNc_shift hk z).2.2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNc w k) hfg
      (hasDerivAt_jacobiNc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiNc (z + (2 * (I * completeEllipticKPrime k))) k = -1 * jacobiNc z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiNc_shift hk z).2.2.2.2.2]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNc w k) hfg
      (hasDerivAt_jacobiNc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiSc_zero hk])

/-- Table 22.5.1, row `sc`: the `z`-derivative of `sc(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiSc_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    HasDerivAt (fun w => jacobiSc w k) (1) (0) ∧
    Tendsto (fun w => (w - (completeEllipticK k)) * jacobiSc w k) (𝓝[≠] (completeEllipticK k))
        (𝓝 (-1 / jacobiComodulus k)) ∧
    HasDerivAt (fun w => jacobiSc w k) (0) (completeEllipticK k + I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiSc w k) (0) (I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiSc w k) (1) (2 * completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiSc w k) (-1)
        (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) ∧
    HasDerivAt (fun w => jacobiSc w k) (-1) (2 * (I * completeEllipticKPrime k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiSc (z + (0)) k = 1 * jacobiSc z k :=
      fun z => by rw [add_zero, one_mul]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSc w k) hfg
      (hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk])
  · have hfg : ∀ z, jacobiSc (z + (completeEllipticK k)) k =
        (-(jacobiComodulus k)⁻¹) * jacobiCs z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiSc_shift hk z).1]
    have hfs : ∀ z, jacobiSc (z + (completeEllipticK k)) k =
        (-(jacobiComodulus k)⁻¹) * (1 / jacobiSc z k) := by
      intro z; rw [hfg, jacobiCs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiSc w k) hfs
      ((hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk]))
      (by simp [jacobiSc_zero hk])
    convert h using 2
    ring
  · have hfg : ∀ z, jacobiSc (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        ((I / jacobiComodulus k)) * jacobiDn z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiSc_shift hk z).2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSc w k) hfg
      (hasDerivAt_jacobiDn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiCn_zero hk])
  · have hfg : ∀ z, jacobiSc (z + (I * completeEllipticKPrime k)) k = (I) * jacobiNd z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiSc_shift hk z).2.2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSc w k) hfg
      (hasDerivAt_jacobiNd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiSd_zero hk])
  · have hfg : ∀ z, jacobiSc (z + (2 * completeEllipticK k)) k = 1 * jacobiSc z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiSc_shift hk z).2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSc w k) hfg
      (hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk])
  · have hfg : ∀ z, jacobiSc
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        -1 * jacobiSc z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiSc_shift hk z).2.2.2.2.1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSc w k) hfg
      (hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk])
  · have hfg : ∀ z, jacobiSc (z + (2 * (I * completeEllipticKPrime k))) k = -1 * jacobiSc z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiSc_shift hk z).2.2.2.2.2]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiSc w k) hfg
      (hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk])

/-- Table 22.5.1, row `ns`: the `z`-derivative of `ns(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiNs_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    Tendsto (fun w => (w - (0)) * jacobiNs w k) (𝓝[≠] (0))
        (𝓝 (1)) ∧
    HasDerivAt (fun w => jacobiNs w k) (0) (completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiNs w k) (0) (completeEllipticK k + I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiNs w k) (k) (I * completeEllipticKPrime k) ∧
    Tendsto (fun w => (w - (2 * completeEllipticK k)) * jacobiNs w k)
        (𝓝[≠] (2 * completeEllipticK k))
        (𝓝 (-1)) ∧
    Tendsto (fun w => (w - (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)))
        * jacobiNs w k)
        (𝓝[≠] (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)))
        (𝓝 (-1)) ∧
    Tendsto (fun w => (w - (2 * (I * completeEllipticKPrime k))) * jacobiNs w k)
        (𝓝[≠] (2 * (I * completeEllipticKPrime k)))
        (𝓝 (1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiNs (z + (0)) k = 1 * jacobiNs z k :=
      fun z => by rw [add_zero, one_mul]
    have hfs : ∀ z, jacobiNs (z + (0)) k = 1 * (1 / jacobiSn z k) := by
      intro z; rw [hfg, jacobiNs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiNs w k) hfs
      ((hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk]))
      (by simp [jacobiSn_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiNs (z + (completeEllipticK k)) k = 1 * jacobiDc z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiNs_shift hk z).1]
        ring
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNs w k) hfg
      (hasDerivAt_jacobiDc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiNc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiNs (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (k) * jacobiCd z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiNs_shift hk z).2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNs w k) hfg
      (hasDerivAt_jacobiCd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiNs (z + (I * completeEllipticKPrime k)) k = (k) * jacobiSn z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiNs_shift hk z).2.2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiNs w k) hfg
      (hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiNs (z + (2 * completeEllipticK k)) k = -1 * jacobiNs z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiNs_shift hk z).2.2.2.1]
        ring
    have hfs : ∀ z, jacobiNs (z + (2 * completeEllipticK k)) k = -1 * (1 / jacobiSn z k) := by
      intro z; rw [hfg, jacobiNs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiNs w k) hfs
      ((hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk]))
      (by simp [jacobiSn_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiNs
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        -1 * jacobiNs z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiNs_shift hk z).2.2.2.2.1]
        ring
    have hfs : ∀ z, jacobiNs
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        -1 * (1 / jacobiSn z k) := by
      intro z; rw [hfg, jacobiNs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiNs w k) hfs
      ((hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk]))
      (by simp [jacobiSn_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiNs (z + (2 * (I * completeEllipticKPrime k))) k = 1 * jacobiNs z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiNs_shift hk z).2.2.2.2.2]
        ring
    have hfs : ∀ z, jacobiNs (z + (2 * (I * completeEllipticKPrime k))) k = 1 *
        (1 / jacobiSn z k) := by
      intro z; rw [hfg, jacobiNs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiNs w k) hfs
      ((hasDerivAt_jacobiSn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCn_zero hk, jacobiDn_zero hk]))
      (by simp [jacobiSn_zero hk])
    convert h using 2

/-- Table 22.5.1, row `ds`: the `z`-derivative of `ds(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiDs_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    Tendsto (fun w => (w - (0)) * jacobiDs w k) (𝓝[≠] (0))
        (𝓝 (1)) ∧
    HasDerivAt (fun w => jacobiDs w k) (0) (completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiDs w k) (I * k * jacobiComodulus k)
        (completeEllipticK k + I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiDs w k) (0) (I * completeEllipticKPrime k) ∧
    Tendsto (fun w => (w - (2 * completeEllipticK k)) * jacobiDs w k)
        (𝓝[≠] (2 * completeEllipticK k))
        (𝓝 (-1)) ∧
    Tendsto (fun w => (w - (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)))
        * jacobiDs w k)
        (𝓝[≠] (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)))
        (𝓝 (1)) ∧
    Tendsto (fun w => (w - (2 * (I * completeEllipticKPrime k))) * jacobiDs w k)
        (𝓝[≠] (2 * (I * completeEllipticKPrime k)))
        (𝓝 (-1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiDs (z + (0)) k = 1 * jacobiDs z k :=
      fun z => by rw [add_zero, one_mul]
    have hfs : ∀ z, jacobiDs (z + (0)) k = 1 * (1 / jacobiSd z k) := by
      intro z; rw [hfg, jacobiDs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiDs w k) hfs
      ((hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk]))
      (by simp [jacobiSd_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiDs (z + (completeEllipticK k)) k = (jacobiComodulus k) * jacobiNc z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiDs_shift hk z).1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDs w k) hfg
      (hasDerivAt_jacobiNc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiSc_zero hk])
  · have hfg : ∀ z, jacobiDs (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (I * k * jacobiComodulus k) * jacobiSd z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiDs_shift hk z).2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDs w k) hfg
      (hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk])
  · have hfg : ∀ z, jacobiDs (z + (I * completeEllipticKPrime k)) k = (-(I * k)) * jacobiCn z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiDs_shift hk z).2.2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiDs w k) hfg
      (hasDerivAt_jacobiCn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiDn_zero hk])
  · have hfg : ∀ z, jacobiDs (z + (2 * completeEllipticK k)) k = -1 * jacobiDs z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiDs_shift hk z).2.2.2.1]
        ring
    have hfs : ∀ z, jacobiDs (z + (2 * completeEllipticK k)) k = -1 * (1 / jacobiSd z k) := by
      intro z; rw [hfg, jacobiDs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiDs w k) hfs
      ((hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk]))
      (by simp [jacobiSd_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiDs
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        1 * jacobiDs z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiDs_shift hk z).2.2.2.2.1]
        ring
    have hfs : ∀ z, jacobiDs
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        1 * (1 / jacobiSd z k) := by
      intro z; rw [hfg, jacobiDs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiDs w k) hfs
      ((hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk]))
      (by simp [jacobiSd_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiDs (z + (2 * (I * completeEllipticKPrime k))) k = -1 * jacobiDs z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiDs_shift hk z).2.2.2.2.2]
        ring
    have hfs : ∀ z, jacobiDs (z + (2 * (I * completeEllipticKPrime k))) k = -1 *
        (1 / jacobiSd z k) := by
      intro z; rw [hfg, jacobiDs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiDs w k) hfs
      ((hasDerivAt_jacobiSd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiNd_zero hk]))
      (by simp [jacobiSd_zero hk])
    convert h using 2

/-- Table 22.5.1, row `cs`: the `z`-derivative of `cs(z, k)` at the regular
special points and the residue at the poles (from Table 22.13.1 and the shifts of Table 22.4.3). -/
@[dlmf 22.5.T1]
theorem jacobiCs_specialDerivs {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    Tendsto (fun w => (w - (0)) * jacobiCs w k) (𝓝[≠] (0))
        (𝓝 (1)) ∧
    HasDerivAt (fun w => jacobiCs w k) (-jacobiComodulus k) (completeEllipticK k) ∧
    HasDerivAt (fun w => jacobiCs w k) (0) (completeEllipticK k + I * completeEllipticKPrime k) ∧
    HasDerivAt (fun w => jacobiCs w k) (0) (I * completeEllipticKPrime k) ∧
    Tendsto (fun w => (w - (2 * completeEllipticK k)) * jacobiCs w k)
        (𝓝[≠] (2 * completeEllipticK k))
        (𝓝 (1)) ∧
    Tendsto (fun w => (w - (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)))
        * jacobiCs w k)
        (𝓝[≠] (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)))
        (𝓝 (-1)) ∧
    Tendsto (fun w => (w - (2 * (I * completeEllipticKPrime k))) * jacobiCs w k)
        (𝓝[≠] (2 * (I * completeEllipticKPrime k)))
        (𝓝 (-1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ z, jacobiCs (z + (0)) k = 1 * jacobiCs z k :=
      fun z => by rw [add_zero, one_mul]
    have hfs : ∀ z, jacobiCs (z + (0)) k = 1 * (1 / jacobiSc z k) := by
      intro z; rw [hfg, jacobiCs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiCs w k) hfs
      ((hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk]))
      (by simp [jacobiSc_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiCs (z + (completeEllipticK k)) k = (-jacobiComodulus k) * jacobiSc z k :=
      fun z => by
        rw [show z + (completeEllipticK k) = z + completeEllipticK k by ring,
                                                                          (jacobiCs_shift hk z).1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCs w k) hfg
      (hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk])
  · have hfg : ∀ z, jacobiCs (z + (completeEllipticK k + I * completeEllipticKPrime k)) k =
        (-(I * jacobiComodulus k)) * jacobiNd z k :=
      fun z => by
        rw [show z + (completeEllipticK k + I * completeEllipticKPrime k) =
            z + completeEllipticK k + I * completeEllipticKPrime k by ring,
                                                                        (jacobiCs_shift hk z).2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCs w k) hfg
      (hasDerivAt_jacobiNd hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiCd_zero hk, jacobiSd_zero hk])
  · have hfg : ∀ z, jacobiCs (z + (I * completeEllipticKPrime k)) k = (-I) * jacobiDn z k :=
      fun z => by
        rw [show z + (I * completeEllipticKPrime k) = z + I * completeEllipticKPrime k by ring,
            (jacobiCs_shift hk z).2.2.1]
    exact (hasDerivAt_of_add_eq_mul (f := fun w => jacobiCs w k) hfg
      (hasDerivAt_jacobiDn hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)))).congr_deriv
          (by simp [jacobiSn_zero hk, jacobiCn_zero hk])
  · have hfg : ∀ z, jacobiCs (z + (2 * completeEllipticK k)) k = 1 * jacobiCs z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k) = z + 2 * completeEllipticK k by ring,
            (jacobiCs_shift hk z).2.2.2.1]
        ring
    have hfs : ∀ z, jacobiCs (z + (2 * completeEllipticK k)) k = 1 * (1 / jacobiSc z k) := by
      intro z; rw [hfg, jacobiCs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiCs w k) hfs
      ((hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk]))
      (by simp [jacobiSc_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiCs
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        -1 * jacobiCs z k :=
      fun z => by
        rw [show z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) =
            z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring,
                (jacobiCs_shift hk z).2.2.2.2.1]
        ring
    have hfs : ∀ z, jacobiCs
        (z + (2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k))) k =
        -1 * (1 / jacobiSc z k) := by
      intro z; rw [hfg, jacobiCs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiCs w k) hfs
      ((hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk]))
      (by simp [jacobiSc_zero hk])
    convert h using 2
  · have hfg : ∀ z, jacobiCs (z + (2 * (I * completeEllipticKPrime k))) k = -1 * jacobiCs z k :=
      fun z => by
        rw [show z + (2 * (I * completeEllipticKPrime k)) = z + 2 *
            (I * completeEllipticKPrime k) by ring,
            (jacobiCs_shift hk z).2.2.2.2.2]
        ring
    have hfs : ∀ z, jacobiCs (z + (2 * (I * completeEllipticKPrime k))) k = -1 *
        (1 / jacobiSc z k) := by
      intro z; rw [hfg, jacobiCs, jacobiPQ_eq_one_div]; rfl
    have h := tendsto_sub_mul_of_add_eq_mul_inv (f := fun w => jacobiCs w k) hfs
      ((hasDerivAt_jacobiSc hk
          (jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide))).congr_deriv
          (by simp [jacobiDc_zero hk, jacobiNc_zero hk]))
      (by simp [jacobiSc_zero hk])
    convert h using 2

end DLMF.JacobiElliptic
end
end
