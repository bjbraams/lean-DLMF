/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
  -/
module

public import DLMF.JacobiElliptic.Cyclic.QuarterPeriodAndThreePoint
import DLMF.JacobiElliptic.Cyclic.MixedCyclicAlgebra
import DLMF.JacobiElliptic.ElementaryIdentities
import DLMF.JacobiElliptic.Addition.SymmetricAndThreePoint

/-!
# Mixed cyclic products of Jacobian elliptic functions

The rank-four three-point cyclic identities DLMF 22.9.22 and 22.9.23, mixing `sn`, `cn` and
`dn`, stated at points where the functions are finite.

## Main results

* `jacobiCyclicS_mul_C_mul_D_mul_D_three_points`: DLMF 22.9.22.
* `jacobiCyclicS_mul_D_mul_C_mul_C_three_points`: DLMF 22.9.23, corrected.

## Implementation notes

**Correction.** In DLMF 22.9.23 the right-hand side repeats `s_{2,3}^{(4)} d_{2,3}^{(4)}`; the
numerically correct last summand is `s_{3,3}^{(4)} d_{3,3}^{(4)}`, which is the form stated.
  -/

public section

open Complex DLMF.Elliptic

open scoped Real

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- DLMF 22.9.22: cyclic identity (three points, rank 4), at points where the
functions are finite. -/
@[dlmf 22.9.E7, dlmf 22.9.E22]
theorem jacobiCyclicS_mul_C_mul_D_mul_D_three_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 3 z k) k) :
    jacobiCyclicS 2 1 3 z k * jacobiCyclicC 2 1 3 z k * jacobiCyclicD 2 2 3 z k *
      jacobiCyclicD 2 3 3 z k + jacobiCyclicS 2 2 3 z k * jacobiCyclicC 2 2 3 z k *
        jacobiCyclicD 2 3 3 z k * jacobiCyclicD 2 1 3 z k + jacobiCyclicS 2 3 3 z k *
          jacobiCyclicC 2 3 3 z k * jacobiCyclicD 2 1 3 z k * jacobiCyclicD 2 2 3 z k =
            (jacobiCyclicKappa k ^ 2 + k ^ 2 - 1) / (1 - jacobiCyclicKappa k ^ 2) *
              (jacobiCyclicS 2 1 3 z k * jacobiCyclicC 2 1 3 z k + jacobiCyclicS 2 2 3 z k *
                jacobiCyclicC 2 2 3 z k + jacobiCyclicS 2 3 3 z k * jacobiCyclicC 2 3 3 z k) := by
  have V := jacobiCyclicArg_two_three_values hk z hreg2
  have W := jacobiSnCnDnk_two_mul_completeEllipticK_div_three hk
  simp only at V W
  obtain ⟨hn, hD, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := V
  obtain ⟨hna, -, hsa, -, -, -, -, E1, E2⟩ := W
  obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
  obtain ⟨ha1, ha2⟩ := jacobi_sq_sum hk hna
  have hκ := jacobiDn_two_mul_completeEllipticK_div_three_ne_zero hk
  have hk0 : k ≠ 0 := ne_zero_of_mem_jacobiModulusDomain hk
  simp only [jacobiCyclicKappa, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  generalize jacobiSn z k = s at *
  generalize jacobiCn z k = c at *
  generalize jacobiDn z k = d at *
  generalize jacobiSn (2 * completeEllipticK k / 3) k = sa at *
  generalize jacobiCn (2 * completeEllipticK k / 3) k = ca at *
  generalize jacobiDn (2 * completeEllipticK k / 3) k = κ at *
  exact MixedCyclicAlgebra.sum_s_mul_c_mul_d_mul_d k s c d sa ca κ h1 h2 ha1 ha2 E1 E2 hD hκ hsa hk0

/-- DLMF 22.9.23: cyclic identity (three points, rank 4; corrected), at points where
the functions are finite. Corrected from the printed DLMF formula: the printed right side repeats
`s_{2,3}^{(4)} d_{2,3}^{(4)}`; the last term is `s_{3,3}^{(4)} d_{3,3}^{(4)}` (printed right side
≈ 4.208 - 0.036i against left side ≈ 0.552 + 0.183i at `k = 0.6`, `z = 0.37 + 0.21i`). -/
@[dlmf 22.9.E7,
  dlmf 22.9.E23 "corrected: last summand s_{3,3} d_{3,3} instead of the repeated s_{2,3} d_{2,3}"]
theorem jacobiCyclicS_mul_D_mul_C_mul_C_three_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg4 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 4 m 3 z k) k) :
    jacobiCyclicS 4 1 3 z k * jacobiCyclicD 4 1 3 z k * jacobiCyclicC 4 2 3 z k *
      jacobiCyclicC 4 3 3 z k + jacobiCyclicS 4 2 3 z k * jacobiCyclicD 4 2 3 z k *
        jacobiCyclicC 4 3 3 z k * jacobiCyclicC 4 1 3 z k + jacobiCyclicS 4 3 3 z k *
          jacobiCyclicD 4 3 3 z k * jacobiCyclicC 4 1 3 z k * jacobiCyclicC 4 2 3 z k =
            jacobiCyclicKappa k ^ 2 / (1 - jacobiCyclicKappa k ^ 2) * (jacobiCyclicS 4 1 3 z k *
              jacobiCyclicD 4 1 3 z k + jacobiCyclicS 4 2 3 z k * jacobiCyclicD 4 2 3 z k +
                jacobiCyclicS 4 3 3 z k * jacobiCyclicD 4 3 3 z k) := by
  have V := jacobiCyclicArg_four_three_values hk z hreg4
  have W := jacobiSnCnDnk_two_mul_completeEllipticK_div_three hk
  simp only at V W
  obtain ⟨hn, hD, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := V
  obtain ⟨hna, -, hsa, -, -, -, -, E1, E2⟩ := W
  obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
  obtain ⟨ha1, ha2⟩ := jacobi_sq_sum hk hna
  have hκ := jacobiDn_two_mul_completeEllipticK_div_three_ne_zero hk
  have hk0 : k ≠ 0 := ne_zero_of_mem_jacobiModulusDomain hk
  simp only [jacobiCyclicKappa, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  generalize jacobiSn z k = s at *
  generalize jacobiCn z k = c at *
  generalize jacobiDn z k = d at *
  generalize jacobiSn (2 * completeEllipticK k / 3) k = sa at *
  generalize jacobiCn (2 * completeEllipticK k / 3) k = ca at *
  generalize jacobiDn (2 * completeEllipticK k / 3) k = κ at *
  exact MixedCyclicAlgebra.sum_s_mul_d_mul_c_mul_c k s c d sa ca κ h1 h2 ha1 ha2 E1 E2 hD hκ hsa hk0

end DLMF.JacobiElliptic

end
end
