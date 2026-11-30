/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
  -/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Algebraic certificates for mixed three-point Jacobi identities

The two rank-four mixed identities of DLMF 22.9.22–22.9.23 reduce to rational
identities on the Jacobi curve and its three-division point. No analytic
hypothesis enters the certificates: they hold over any field of characteristic
zero with the stated nonzero denominators.

## Main results

* `MixedCyclicAlgebra.sum_s_mul_c_mul_d_mul_d`: the `sn cn dn dn` identity.
* `MixedCyclicAlgebra.sum_s_mul_d_mul_c_mul_c`: the `sn dn cn cn` identity.
-/

public noncomputable section

namespace DLMF.JacobiElliptic.MixedCyclicAlgebra

/-- The three-division equations select the branch `ca (1 + κ) = κ`. -/
private theorem division_cosine_mul {K : Type*} [Field K] [CharZero K] {k sa ca κ : K}
    (ha1 : sa ^ 2 + ca ^ 2 = 1) (ha2 : k ^ 2 * sa ^ 2 + κ ^ 2 = 1)
    (E1 : 1 - k ^ 2 * sa ^ 4 = 2 * ca * κ)
    (E2 : ca ^ 2 - sa ^ 2 * κ ^ 2 = -2 * ca ^ 2 * κ) (hκ : κ ≠ 0) :
    ca * (1 + κ) = κ := by
  have hsq : κ ^ 2 = ca ^ 2 * (1 + κ) ^ 2 := by
    linear_combination -E2 - κ ^ 2 * ha1
  have hca : ca ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hκ) (by simpa [h] using hsq)
  have hbase : κ ^ 2 + ca ^ 2 * (1 - κ ^ 2) = 2 * ca * κ := by
    linear_combination E1 + sa ^ 2 * ha2 + (1 - κ ^ 2) * ha1
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) hca)
  linear_combination hbase - hsq

/-- The two shift sums and products reduce to polynomials in `sn(u)²` and the division point. -/
private theorem shifted_polynomials {K : Type*} [Field K]
    {x b r A m C F D : K} (hb : b * (1 + r) = r) (hr : 1 + r ≠ 0)
    (hA : A = 1 - b ^ 2) (hA0 : A ≠ 0) (hm : m * A = 1 - r ^ 2)
    (hC : C = 1 - x) (hF : F = 1 - m * x) (hD : D = 1 - (1 - r ^ 2) * x) :
    let P := 2 * b ^ 2 * r - 2 * A * F * r
    let Q := 2 * (-b * r ^ 2 + m * A * C * b)
    (1 - r ^ 2) * ((F * r ^ 2 - m ^ 2 * x * C * A * b ^ 2) * D + F * r * P +
      2 * m * A * b ^ 2 * F * (C - r ^ 2 * x)) =
        (r ^ 2 + m - 1) * (D ^ 3 + P * D) ∧
    (1 - r ^ 2) * ((C * b ^ 2 - x * F * A * r ^ 2) * D - C * b * Q +
      2 * C * A * r * (r * F - m * x * b ^ 2 * r)) =
        r ^ 2 * (D ^ 3 + Q * D) := by
  dsimp
  have hb' := (eq_div_iff hr).2 hb
  have hAval : A = (1 + 2 * r) / (1 + r) ^ 2 := by
    rw [hA, hb']
    field_simp
    ring
  have hnum : 1 + 2 * r ≠ 0 := fun h => hA0 (by rw [hAval, h, zero_div])
  have hm' : m = (1 - r ^ 2) * (1 + r) ^ 2 / (1 + 2 * r) := by
    rw [(eq_div_iff hA0).2 hm, hAval, div_div_eq_mul_div]
  rw [hD, hC, hF, hm', hAval, hb']
  generalize hp : 1 + r = p at hr ⊢
  generalize hq : 1 + 2 * r = q at hnum ⊢
  constructor <;> field_simp <;> subst p <;> subst q <;> ring

/-- The rank-four mixed cyclic identity follows algebraically from the Jacobi
quadratic relations and the three-division relations, over any characteristic-zero field. -/
theorem sum_s_mul_c_mul_d_mul_d {K : Type*} [Field K] [CharZero K]
    (k s c d sa ca κ : K)
    (h1 : s ^ 2 + c ^ 2 = 1) (h2 : k ^ 2 * s ^ 2 + d ^ 2 = 1)
    (ha1 : sa ^ 2 + ca ^ 2 = 1) (ha2 : k ^ 2 * sa ^ 2 + κ ^ 2 = 1)
    (E1 : 1 - k ^ 2 * sa ^ 4 = 2 * ca * κ)
    (E2 : ca ^ 2 - sa ^ 2 * κ ^ 2 = -2 * ca ^ 2 * κ)
    (hD : 1 - k ^ 2 * s ^ 2 * sa ^ 2 ≠ 0) (hκ : κ ≠ 0)
    (hsa : sa ≠ 0) (hk0 : k ≠ 0) :
    s * c * ((d * κ - k ^ 2 * s * c * sa * ca) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) *
      ((d * κ + k ^ 2 * s * c * sa * ca) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) + ((s * ca * κ + sa * c *
        d) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) * ((c * ca - s * d * sa * κ) / (1 - k ^ 2 * s ^ 2 * sa ^
        2)) *
        ((d * κ + k ^ 2 * s * c * sa * ca) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) * d + (-((s * ca * κ - sa
          * c * d) / (1 - k ^ 2 * s ^ 2 * sa ^ 2))) *
          (-((c * ca + s * d * sa * κ) / (1 - k ^ 2 * s ^ 2 * sa ^ 2))) * d * ((d * κ - k ^ 2 * s *
            c * sa * ca) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) =
            (κ ^ 2 + k ^ 2 - 1) / (1 - κ ^ 2) *
              (s * c + ((s * ca * κ + sa * c * d) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) *
                ((c * ca - s * d * sa * κ) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) + (-((s * ca * κ - sa * c
                  * d) / (1 - k ^ 2 * s ^ 2 * sa ^ 2))) * (-((c * ca + s * d * sa * κ) / (1 - k ^ 2
                  * s ^ 2 * sa ^ 2)))) := by
  generalize hDdef : 1 - k ^ 2 * s ^ 2 * sa ^ 2 = D at hD ⊢
  have hE : 1 - κ ^ 2 ≠ 0 := by
    rw [show 1 - κ ^ 2 = k ^ 2 * sa ^ 2 by linear_combination -ha2]
    exact mul_ne_zero (pow_ne_zero 2 hk0) (pow_ne_zero 2 hsa)
  have hb := division_cosine_mul ha1 ha2 E1 E2 hκ
  have hr : 1 + κ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hb
    exact hκ hb.symm
  have hA : sa ^ 2 = 1 - ca ^ 2 := by linear_combination ha1
  have hm : k ^ 2 * sa ^ 2 = 1 - κ ^ 2 := by linear_combination ha2
  have hC : c ^ 2 = 1 - s ^ 2 := by linear_combination h1
  have hF : d ^ 2 = 1 - k ^ 2 * s ^ 2 := by linear_combination h2
  have hD' : D = 1 - (1 - κ ^ 2) * s ^ 2 := by
    linear_combination -hDdef - s ^ 2 * hm
  have h := (shifted_polynomials hb hr hA (pow_ne_zero 2 hsa) hm hC hF hD').1
  field_simp
  linear_combination s * c * h

/-- The rank-four mixed cyclic identity follows algebraically from the Jacobi
quadratic relations and the three-division relations, over any characteristic-zero field. -/
theorem sum_s_mul_d_mul_c_mul_c {K : Type*} [Field K] [CharZero K]
    (k s c d sa ca κ : K)
    (h1 : s ^ 2 + c ^ 2 = 1) (h2 : k ^ 2 * s ^ 2 + d ^ 2 = 1)
    (ha1 : sa ^ 2 + ca ^ 2 = 1) (ha2 : k ^ 2 * sa ^ 2 + κ ^ 2 = 1)
    (E1 : 1 - k ^ 2 * sa ^ 4 = 2 * ca * κ)
    (E2 : ca ^ 2 - sa ^ 2 * κ ^ 2 = -2 * ca ^ 2 * κ)
    (hD : 1 - k ^ 2 * s ^ 2 * sa ^ 2 ≠ 0) (hκ : κ ≠ 0)
    (hsa : sa ≠ 0) (hk0 : k ≠ 0) :
    s * d * ((-c * ca - s * d * sa * κ) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) *
      ((-c * ca + s * d * sa * κ) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) + ((-s * ca * κ + sa * c * d) / (1
        - k ^ 2 * s ^ 2 * sa ^ 2)) * ((d * κ + k ^ 2 * s * c * sa * ca) / (1 - k ^ 2 * s ^ 2 * sa ^
        2)) *
        ((-c * ca + s * d * sa * κ) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) * c + ((-s * ca * κ - sa * c *
          d) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) *
          ((d * κ - k ^ 2 * s * c * sa * ca) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) * c * ((-c * ca - s * d
            * sa * κ) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) =
            κ ^ 2 / (1 - κ ^ 2) * (s *
              d + ((-s * ca * κ + sa * c * d) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) * ((d * κ + k ^ 2 * s
                * c * sa * ca) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) +
                ((-s * ca * κ - sa * c * d) / (1 - k ^ 2 * s ^ 2 * sa ^ 2)) * ((d * κ - k ^ 2 * s *
                  c * sa * ca) / (1 - k ^ 2 * s ^ 2 * sa ^ 2))) := by
  generalize hDdef : 1 - k ^ 2 * s ^ 2 * sa ^ 2 = D at hD ⊢
  have hE : 1 - κ ^ 2 ≠ 0 := by
    rw [show 1 - κ ^ 2 = k ^ 2 * sa ^ 2 by linear_combination -ha2]
    exact mul_ne_zero (pow_ne_zero 2 hk0) (pow_ne_zero 2 hsa)
  have hb := division_cosine_mul ha1 ha2 E1 E2 hκ
  have hr : 1 + κ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hb
    exact hκ hb.symm
  have hA : sa ^ 2 = 1 - ca ^ 2 := by linear_combination ha1
  have hm : k ^ 2 * sa ^ 2 = 1 - κ ^ 2 := by linear_combination ha2
  have hC : c ^ 2 = 1 - s ^ 2 := by linear_combination h1
  have hF : d ^ 2 = 1 - k ^ 2 * s ^ 2 := by linear_combination h2
  have hD' : D = 1 - (1 - κ ^ 2) * s ^ 2 := by
    linear_combination -hDdef - s ^ 2 * hm
  have h := (shifted_polynomials hb hr hA (pow_ne_zero 2 hsa) hm hC hF hD').2
  field_simp
  linear_combination s * d * h

end DLMF.JacobiElliptic.MixedCyclicAlgebra
