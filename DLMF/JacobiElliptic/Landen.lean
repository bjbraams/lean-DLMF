/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.JacobiElliptic.Basic.Definitions

/-!
# Jacobian elliptic functions: Landen transformations (DLMF §22.7)

The descending and ascending Landen moduli and the Landen transformations of the Jacobian
elliptic functions (DLMF §22.7).

## Main definitions

* `jacobiLandenDescModulus`: the descending modulus `k₁ = (1 - k')/(1 + k')` (DLMF 22.7.1).
* `jacobiLandenAscModulus`, `jacobiLandenAscComodulus`: the ascending pair `k₂ = 2√k/(1 + k)`,
  `k₂' = (1 - k)/(1 + k)` (DLMF 22.7.5, principal square root).

## Main results

* `jacobiLandenAscComodulus_sq`: `k₂'² = 1 - k₂²` for `k ≠ -1`.
* `jacobiSnCnDn_landen_descending`: the descending transformation DLMF 22.7.2–22.7.4.
* `jacobiSnCnDn_landen_ascending`: the ascending transformation DLMF 22.7.6–22.7.8.

## Implementation notes

DLMF *defines* `k₂'` by the quotient; it satisfies `k₂'² = 1 - k₂²`, and it is the principal
`√(1 - k₂²)` for `0 < k < 1` but not for all complex `k` (e.g. `k = 1.3 + 0.4i`). The
transformation formulas have been checked numerically for real and complex `k` with these
definitions.
-/

public section

open Complex DLMF.Elliptic
open scoped Real

noncomputable section

namespace DLMF.JacobiElliptic

/-- The descending Landen modulus `k₁ = (1 - k')/(1 + k')` (DLMF 22.7.1). -/
@[expose,
  dlmf 22.7.E1]
def jacobiLandenDescModulus (k : ℂ) : ℂ := (1 - jacobiComodulus k) / (1 + jacobiComodulus k)

/-- The defining equation of `jacobiLandenDescModulus`. -/
theorem jacobiLandenDescModulus_def (k : ℂ) :
    jacobiLandenDescModulus k = (1 - jacobiComodulus k) / (1 + jacobiComodulus k) := rfl

/-- The ascending Landen modulus `k₂ = 2√k/(1 + k)` (DLMF 22.7.5, principal square root). -/
@[expose,
  dlmf 22.7.E5]
def jacobiLandenAscModulus (k : ℂ) : ℂ := 2 * k ^ (1 / 2 : ℂ) / (1 + k)

/-- The defining equation of `jacobiLandenAscModulus`. -/
theorem jacobiLandenAscModulus_def (k : ℂ) :
    jacobiLandenAscModulus k = 2 * k ^ (1 / 2 : ℂ) / (1 + k) := rfl

/-- The ascending complementary Landen modulus `k₂' = (1 - k)/(1 + k)` (DLMF 22.7.5). -/
@[expose,
  dlmf 22.7.E5]
def jacobiLandenAscComodulus (k : ℂ) : ℂ := (1 - k) / (1 + k)

/-- The defining equation of `jacobiLandenAscComodulus`. -/
theorem jacobiLandenAscComodulus_def (k : ℂ) :
    jacobiLandenAscComodulus k = (1 - k) / (1 + k) := rfl

/-- `k₂'² = 1 - k₂²` for `k ≠ -1` (DLMF 22.7.5). -/
@[dlmf 22.7.E5]
theorem jacobiLandenAscComodulus_sq {k : ℂ} (hk : 1 + k ≠ 0) :
    jacobiLandenAscComodulus k ^ 2 = 1 - jacobiLandenAscModulus k ^ 2 := by
  have hs : (k ^ (1 / 2 : ℂ)) ^ 2 = k := by
    rw [one_div]; exact cpow_ofNat_inv_pow k 2
  rw [jacobiLandenAscComodulus, jacobiLandenAscModulus, div_pow, div_pow, mul_pow, hs]
  field_simp
  ring

/-- **Admitted.** DLMF 22.7.2–22.7.4 (descending Landen transformation): with
`k₁ = (1 - k')/(1 + k')` and `w = z/(1 + k₁)`,
`sn(z, k) = (1 + k₁) sn(w, k₁)/(1 + k₁ sn²(w, k₁))`,
`cn(z, k) = cn(w, k₁) dn(w, k₁)/(1 + k₁ sn²(w, k₁))`,
`dn(z, k) = (dn²(w, k₁) - (1 - k₁))/(1 + k₁ - dn²(w, k₁))`, where the functions are finite and
the denominators nonzero. -/
@[dlmf 22.7.E2, dlmf 22.7.E3, dlmf 22.7.E4]
theorem jacobiSnCnDn_landen_descending {k : ℂ} (hk : k ∈ jacobiModulusDomain) {z : ℂ}
    (hn : IsJacobiRegular .n z k)
    (hn₁ : IsJacobiRegular .n (z / (1 + jacobiLandenDescModulus k)) (jacobiLandenDescModulus k))
    (h₁ : 1 + jacobiLandenDescModulus k *
      jacobiSn (z / (1 + jacobiLandenDescModulus k)) (jacobiLandenDescModulus k) ^ 2 ≠ 0)
    (h₂ : 1 + jacobiLandenDescModulus k -
      jacobiDn (z / (1 + jacobiLandenDescModulus k)) (jacobiLandenDescModulus k) ^ 2 ≠ 0) :
    let k₁ := jacobiLandenDescModulus k
    let w := z / (1 + k₁)
    jacobiSn z k = (1 + k₁) * jacobiSn w k₁ / (1 + k₁ * jacobiSn w k₁ ^ 2) ∧
      jacobiCn z k = jacobiCn w k₁ * jacobiDn w k₁ / (1 + k₁ * jacobiSn w k₁ ^ 2) ∧
      jacobiDn z k = (jacobiDn w k₁ ^ 2 - (1 - k₁)) / (1 + k₁ - jacobiDn w k₁ ^ 2) := by
  sorry

/-- **Admitted.** DLMF 22.7.6–22.7.8 (ascending Landen transformation): with
`k₂ = 2√k/(1 + k)`, `k₂' = (1 - k)/(1 + k)` and `w = z/(1 + k₂')`,
`sn(z, k) = (1 + k₂') sn(w, k₂) cn(w, k₂)/dn(w, k₂)`,
`cn(z, k) = (1 + k₂')(dn²(w, k₂) - k₂')/(k₂² dn(w, k₂))`,
`dn(z, k) = (1 - k₂')(dn²(w, k₂) + k₂')/(k₂² dn(w, k₂))`, where the functions are finite and
`dn(w, k₂) ≠ 0`. -/
@[dlmf 22.7.E6, dlmf 22.7.E7, dlmf 22.7.E8]
theorem jacobiSnCnDn_landen_ascending {k : ℂ} (hk : k ∈ jacobiModulusDomain) {z : ℂ}
    (hn : IsJacobiRegular .n z k)
    (hn₂ : IsJacobiRegular .n (z / (1 + jacobiLandenAscComodulus k)) (jacobiLandenAscModulus k))
    (hd₂ : jacobiDn (z / (1 + jacobiLandenAscComodulus k)) (jacobiLandenAscModulus k) ≠ 0) :
    let k₂ := jacobiLandenAscModulus k
    let k₂' := jacobiLandenAscComodulus k
    let w := z / (1 + k₂')
    jacobiSn z k = (1 + k₂') * jacobiSn w k₂ * jacobiCn w k₂ / jacobiDn w k₂ ∧
      jacobiCn z k = (1 + k₂') * (jacobiDn w k₂ ^ 2 - k₂') / (k₂ ^ 2 * jacobiDn w k₂) ∧
      jacobiDn z k = (1 - k₂') * (jacobiDn w k₂ ^ 2 + k₂') / (k₂ ^ 2 * jacobiDn w k₂) := by
  sorry

end DLMF.JacobiElliptic
