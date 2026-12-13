/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
  -/
module

public import DLMF.JacobiElliptic.Cyclic.QuarterPeriodAndThreePoint
import DLMF.JacobiElliptic.ElementaryIdentities
import DLMF.JacobiElliptic.Addition.SymmetricAndThreePoint

/-!
# Cyclic triple products of Jacobian elliptic functions

The cyclic identities DLMF 22.9.14–22.9.21 among products and powers of equally spaced
Jacobian values, stated at points where the functions are finite.

## Main results

* `jacobiCyclicC_triple_prod_three_points`, `jacobiCyclicD_triple_prod_three_points`,
  `jacobiCyclicS_mul_C_mul_C_three_points`:
  three-point identities DLMF 22.9.14–22.9.16.
* `jacobiCyclicD_triple_prod_four_points`, `jacobiCyclicD_sq_mul_four_points`,
  `jacobiCyclicC_mul_S_mul_D_four_points`: four-point
  identities DLMF 22.9.17–22.9.19.
* `jacobiCyclicD_cube_mul_two_points`, `jacobiCyclicC_mul_S_mul_C_mul_S_two_points`: two-point
  identities DLMF 22.9.20
  and 22.9.21.
    -/

public section

open Complex DLMF.Elliptic

open scoped Real

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

namespace ThreePointAlgebra

/-- The triple product of the values of `cn` at three points spaced by `4K/3`, in algebraic
form (notation of `DLMF.JacobiElliptic.ThreePointAlgebra.cn_pairwise_sum`):
`y₁ y₂ y₃ = κ² / (1 - κ²) · (y₁ + y₂ + y₃)`. -/
theorem cn_triple_prod {s c d sa ca κ k D y₁ y₂ y₃ : ℂ} (h1 : s ^ 2 + c ^ 2 = 1)
    (h2 : k ^ 2 * s ^ 2 + d ^ 2 = 1) (ha1 : sa ^ 2 + ca ^ 2 = 1)
    (ha2 : k ^ 2 * sa ^ 2 + κ ^ 2 = 1) (hca : ca * (1 + κ) = κ)
    (hDdef : 1 - k ^ 2 * s ^ 2 * sa ^ 2 = D) (hD : D ≠ 0) (hE : 1 - κ ^ 2 ≠ 0)
    (f₁ : y₁ = c) (f₂ : y₂ = (-c * ca - s * d * sa * κ) / D)
    (f₃ : y₃ = (-c * ca + s * d * sa * κ) / D) :
    y₁ * y₂ * y₃ = κ ^ 2 / (1 - κ ^ 2) * (y₁ + y₂ + y₃) := by
  subst y₁ y₂ y₃
  field_simp
  linear_combination (κ ^ 2 * c * (D - 2 * ca - k ^ 2 * s ^ 2 * sa ^ 2 + 1)) * hDdef + (c * ca ^ 2 *
      (1 - κ ^ 2)) * h1 + (κ ^ 2 * c * s ^ 2 * sa ^ 2 * (κ ^ 2 - 1)) * h2 + (κ ^ 2 * c * s ^ 2 *
      (κ ^ 2 + k ^ 2 * s ^ 2 * (-κ ^ 2 - k ^ 2 * sa ^ 2 + 1) - 1)) * ha1 + (c * s ^ 2 * (2 * κ - 2 *
      ca + k ^ 2 * s ^ 2 * (-2 * κ + ca ^ 2 + 2 * ca))) * ha2 + (c * (-κ * ca + κ + ca + k ^ 2 *
      s ^ 4 * (κ ^ 3 * ca + κ ^ 3 - κ ^ 2 * ca - 2 * κ ^ 2 + κ * ca * k ^ 2 * sa ^ 2 - κ * ca + κ *
      k ^ 2 * sa ^ 2 - κ - ca * k ^ 2 * sa ^ 2 + ca - 2 * k ^ 2 * sa ^ 2 + 2) + s ^ 2 * (-κ ^ 3 *
      ca - κ ^ 3 + κ ^ 2 * ca + 2 * κ ^ 2 + κ * ca - 2 * κ * k ^ 2 * sa ^ 2 + κ - ca + 2 * k ^ 2 *
      sa ^ 2 - 2))) * hca

/-- The mixed cyclic sum `Σ sₘ cₘ₊₁ cₘ₊₂` of the values of `sn` and `cn` at three points spaced
by `4K/3`, in algebraic form (notation of `DLMF.JacobiElliptic.ThreePointAlgebra.sn_pairwise_sum`
and `DLMF.JacobiElliptic.ThreePointAlgebra.cn_pairwise_sum`):
`x₁ y₂ y₃ + x₂ y₃ y₁ + x₃ y₁ y₂ = κ (κ + 2) / (1 - κ²) · (x₁ + x₂ + x₃)`. -/
theorem sn_mul_cn_mul_cn_sum {s c d sa ca κ k D x₁ x₂ x₃ y₁ y₂ y₃ : ℂ} (h1 : s ^ 2 + c ^ 2 = 1)
    (h2 : k ^ 2 * s ^ 2 + d ^ 2 = 1) (ha1 : sa ^ 2 + ca ^ 2 = 1)
    (ha2 : k ^ 2 * sa ^ 2 + κ ^ 2 = 1) (hca : ca * (1 + κ) = κ)
    (hDdef : 1 - k ^ 2 * s ^ 2 * sa ^ 2 = D) (hD : D ≠ 0) (hE : 1 - κ ^ 2 ≠ 0)
    (e₁ : x₁ = s) (e₂ : x₂ = (-s * ca * κ + sa * c * d) / D)
    (e₃ : x₃ = (-s * ca * κ - sa * c * d) / D) (f₁ : y₁ = c)
    (f₂ : y₂ = (-c * ca - s * d * sa * κ) / D) (f₃ : y₃ = (-c * ca + s * d * sa * κ) / D) :
    x₁ * y₂ * y₃ + x₂ * y₃ * y₁ + x₃ * y₁ * y₂ =
      κ * (κ + 2) / (1 - κ ^ 2) * (x₁ + x₂ + x₃) := by
  subst x₁ x₂ x₃ y₁ y₂ y₃
  field_simp
  linear_combination (κ * s * (D * κ + 2 * D - 2 * κ ^ 2 * ca - 4 * κ * ca + κ - k ^ 2 * s ^ 2 *
      sa ^ 2 * (κ + 2) + 2)) * hDdef + (s * (-2 * κ ^ 3 * ca ^ 2 - 2 * κ ^ 3 * d ^ 2 * sa ^ 2 -
      κ ^ 2 * ca ^ 2 + 2 * κ * ca ^ 2 + 2 * κ * d ^ 2 * sa ^ 2 + ca ^ 2)) * h1 + (κ * s * sa ^ 2 *
      (-2 * κ ^ 2 + s ^ 2 * (κ ^ 3 + 2 * κ ^ 2 - κ - 2) + 2)) * h2 + (κ * s * (-2 * κ ^ 2 + k ^ 2 *
      s ^ 4 * (-κ ^ 3 - 2 * κ ^ 2 - κ * k ^ 2 * sa ^ 2 + κ - 2 * k ^ 2 * sa ^ 2 + 2) + s ^ 2 *
      (κ ^ 3 + 2 * κ ^ 2 - κ - 2) + 2)) * ha1 + (s ^ 3 * (4 * κ - 2 * ca - k ^ 2 * s ^ 2 * (2 * κ +
      ca ^ 2))) * ha2 + (s * (2 * κ ^ 2 - κ * ca + κ + ca + k ^ 2 * s ^ 4 * (κ ^ 3 * ca + κ ^ 3 +
      κ ^ 2 * ca + κ * ca * k ^ 2 * sa ^ 2 - κ * ca + κ * k ^ 2 * sa ^ 2 - κ + ca * k ^ 2 * sa ^ 2 -
      ca) + s ^ 2 * (-κ ^ 3 * ca - κ ^ 3 + κ ^ 2 * ca - 2 * κ ^ 2 * k ^ 2 * sa ^ 2 + 2 * κ ^ 2 + κ *
      ca - 2 * κ * k ^ 2 * sa ^ 2 + κ - ca + 2 * k ^ 2 * sa ^ 2 - 2))) * hca

end ThreePointAlgebra

/-- DLMF 22.9.14: cyclic identity (three points, rank 3), at points where the
functions are finite. -/
@[dlmf 22.9.E7, dlmf 22.9.E14]
theorem jacobiCyclicC_triple_prod_three_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg4 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 4 m 3 z k) k) :
    jacobiCyclicC 4 1 3 z k * jacobiCyclicC 4 2 3 z k * jacobiCyclicC 4 3 3 z k =
      jacobiCyclicKappa k ^ 2 / (1 - jacobiCyclicKappa k ^ 2) * (jacobiCyclicC 4 1 3 z k +
        jacobiCyclicC 4 2 3 z k + jacobiCyclicC 4 3 3 z k) := by
  have V := jacobiCyclicArg_four_three_values hk z hreg4
  simp only at V
  obtain ⟨hn, hD, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := V
  have R := jacobiSnCnDn_two_mul_completeEllipticK_div_three_relations hk
  simp only at R
  obtain ⟨ha1, ha2, hca, -, -, hE, -⟩ := R
  obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
  exact ThreePointAlgebra.cn_triple_prod h1 h2 ha1 ha2 hca rfl hD hE e2 e5 e8

/-- DLMF 22.9.15: cyclic identity (three points, rank 3), at points where the
functions are finite. -/
@[dlmf 22.9.E7, dlmf 22.9.E15]
theorem jacobiCyclicD_triple_prod_three_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 3 z k) k) :
    jacobiCyclicD 2 1 3 z k * jacobiCyclicD 2 2 3 z k * jacobiCyclicD 2 3 3 z k =
      (jacobiCyclicKappa k ^ 2 + k ^ 2 - 1) / (1 - jacobiCyclicKappa k ^ 2) *
        (jacobiCyclicD 2 1 3 z k + jacobiCyclicD 2 2 3 z k + jacobiCyclicD 2 3 3 z k) := by
  have V := jacobiCyclicArg_two_three_values hk z hreg2
  simp only at V
  obtain ⟨hn, hD, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := V
  have R := jacobiSnCnDn_two_mul_completeEllipticK_div_three_relations hk
  simp only at R
  obtain ⟨ha1, ha2, hca, -, -, hE, -⟩ := R
  obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
  exact ThreePointAlgebra.dn_triple_prod h1 h2 ha1 ha2 hca rfl hD hE e3 e6 e9

/-- DLMF 22.9.16: cyclic identity (three points, rank 3), at points where the
functions are finite. -/
@[dlmf 22.9.E7, dlmf 22.9.E16]
theorem jacobiCyclicS_mul_C_mul_C_three_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg4 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 4 m 3 z k) k) :
    jacobiCyclicS 4 1 3 z k * jacobiCyclicC 4 2 3 z k * jacobiCyclicC 4 3 3 z k +
      jacobiCyclicS 4 2 3 z k * jacobiCyclicC 4 3 3 z k * jacobiCyclicC 4 1 3 z k +
        jacobiCyclicS 4 3 3 z k * jacobiCyclicC 4 1 3 z k * jacobiCyclicC 4 2 3 z k =
          jacobiCyclicKappa k * (jacobiCyclicKappa k + 2) / (1 - jacobiCyclicKappa k ^ 2) *
            (jacobiCyclicS 4 1 3 z k + jacobiCyclicS 4 2 3 z k + jacobiCyclicS 4 3 3 z k) := by
  have V := jacobiCyclicArg_four_three_values hk z hreg4
  simp only at V
  obtain ⟨hn, hD, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := V
  have R := jacobiSnCnDn_two_mul_completeEllipticK_div_three_relations hk
  simp only at R
  obtain ⟨ha1, ha2, hca, -, -, hE, -⟩ := R
  obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
  exact ThreePointAlgebra.sn_mul_cn_mul_cn_sum h1 h2 ha1 ha2 hca rfl hD hE e1 e4 e7 e2 e5 e8

/-- DLMF 22.9.17: cyclic identity (four points, rank 3 (both signs)), at points where
the functions are finite. -/
@[dlmf 22.9.E17]
theorem jacobiCyclicD_triple_prod_four_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 4 z k) k) :
    jacobiCyclicD 2 1 4 z k * jacobiCyclicD 2 2 4 z k * jacobiCyclicD 2 3 4 z k +
      jacobiCyclicD 2 2 4 z k * jacobiCyclicD 2 3 4 z k * jacobiCyclicD 2 4 4 z k +
        jacobiCyclicD 2 3 4 z k * jacobiCyclicD 2 4 4 z k * jacobiCyclicD 2 1 4 z k +
          jacobiCyclicD 2 4 4 z k * jacobiCyclicD 2 1 4 z k * jacobiCyclicD 2 2 4 z k =
            jacobiComodulus k * (jacobiCyclicD 2 1 4 z k + jacobiCyclicD 2 2 4 z k +
              jacobiCyclicD 2 3 4 z k + jacobiCyclicD 2 4 4 z k) ∧
    jacobiCyclicD 2 1 4 z k * jacobiCyclicD 2 2 4 z k * jacobiCyclicD 2 3 4 z k -
      jacobiCyclicD 2 2 4 z k * jacobiCyclicD 2 3 4 z k * jacobiCyclicD 2 4 4 z k +
        jacobiCyclicD 2 3 4 z k * jacobiCyclicD 2 4 4 z k * jacobiCyclicD 2 1 4 z k -
          jacobiCyclicD 2 4 4 z k * jacobiCyclicD 2 1 4 z k * jacobiCyclicD 2 2 4 z k =
            jacobiComodulus k * (-jacobiCyclicD 2 1 4 z k + jacobiCyclicD 2 2 4 z k -
              jacobiCyclicD 2 3 4 z k + jacobiCyclicD 2 4 4 z k) := by
  obtain ⟨a1, a2, a3, a4⟩ := jacobiCyclicArg_two_four k z
  have hn := hreg2 1
  have hnw := hreg2 2
  have hn3 := hreg2 3
  have hn4 := hreg2 4
  rw [a1] at hn; rw [a2] at hnw; rw [a3] at hn3; rw [a4] at hn4
  have hd := jacobiPQ_ne_zero (by decide) (isJacobiRegular_d_of_n_add_completeEllipticK hk hn3) hn
  have hdw := jacobiPQ_ne_zero (by decide) (isJacobiRegular_d_of_n_add_completeEllipticK hk hn4) hnw
  obtain ⟨-, -, v3⟩ := jacobiSnCnDnk_add_completeEllipticK hk hn
  obtain ⟨-, -, w3⟩ := jacobiSnCnDnk_add_completeEllipticK hk hnw
  simp only [jacobiCyclicD, a1, a2, a3, a4, v3, w3]
  change jacobiDn z k ≠ 0 at hd
  change jacobiDn _ k ≠ 0 at hdw
  generalize z + completeEllipticK k / 2 = w at *
  constructor <;> field_simp <;> ring

/-- DLMF 22.9.18: cyclic identity (four points, rank 3 (both signs)), at points where
the functions are finite. -/
@[dlmf 22.9.E18]
theorem jacobiCyclicD_sq_mul_four_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 4 z k) k) :
    jacobiCyclicD 2 1 4 z k ^ 2 * jacobiCyclicD 2 3 4 z k + jacobiCyclicD 2 2 4 z k ^ 2 *
      jacobiCyclicD 2 4 4 z k + jacobiCyclicD 2 3 4 z k ^ 2 * jacobiCyclicD 2 1 4 z k +
        jacobiCyclicD 2 4 4 z k ^ 2 * jacobiCyclicD 2 2 4 z k = jacobiComodulus k *
          (jacobiCyclicD 2 1 4 z k + jacobiCyclicD 2 2 4 z k + jacobiCyclicD 2 3 4 z k +
            jacobiCyclicD 2 4 4 z k) ∧
    jacobiCyclicD 2 1 4 z k ^ 2 * jacobiCyclicD 2 3 4 z k - jacobiCyclicD 2 2 4 z k ^ 2 *
      jacobiCyclicD 2 4 4 z k + jacobiCyclicD 2 3 4 z k ^ 2 * jacobiCyclicD 2 1 4 z k -
        jacobiCyclicD 2 4 4 z k ^ 2 * jacobiCyclicD 2 2 4 z k = jacobiComodulus k *
          (jacobiCyclicD 2 1 4 z k - jacobiCyclicD 2 2 4 z k + jacobiCyclicD 2 3 4 z k -
            jacobiCyclicD 2 4 4 z k) := by
  obtain ⟨a1, a2, a3, a4⟩ := jacobiCyclicArg_two_four k z
  have hn := hreg2 1
  have hnw := hreg2 2
  have hn3 := hreg2 3
  have hn4 := hreg2 4
  rw [a1] at hn; rw [a2] at hnw; rw [a3] at hn3; rw [a4] at hn4
  have hd := jacobiPQ_ne_zero (by decide) (isJacobiRegular_d_of_n_add_completeEllipticK hk hn3) hn
  have hdw := jacobiPQ_ne_zero (by decide) (isJacobiRegular_d_of_n_add_completeEllipticK hk hn4) hnw
  obtain ⟨-, -, v3⟩ := jacobiSnCnDnk_add_completeEllipticK hk hn
  obtain ⟨-, -, w3⟩ := jacobiSnCnDnk_add_completeEllipticK hk hnw
  simp only [jacobiCyclicD, a1, a2, a3, a4, v3, w3]
  change jacobiDn z k ≠ 0 at hd
  change jacobiDn _ k ≠ 0 at hdw
  generalize z + completeEllipticK k / 2 = w at *
  constructor <;> field_simp

/-- DLMF 22.9.19: cyclic identity (four points, rank 3), at points where the functions
are finite. -/
@[dlmf 22.9.E19]
theorem jacobiCyclicC_mul_S_mul_D_four_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 4 z k) k) :
    jacobiCyclicC 2 1 4 z k * jacobiCyclicS 2 1 4 z k * jacobiCyclicD 2 3 4 z k +
      jacobiCyclicC 2 3 4 z k * jacobiCyclicS 2 3 4 z k * jacobiCyclicD 2 1 4 z k = 0 ∧
    jacobiCyclicC 2 2 4 z k * jacobiCyclicS 2 2 4 z k * jacobiCyclicD 2 4 4 z k +
      jacobiCyclicC 2 4 4 z k * jacobiCyclicS 2 4 4 z k * jacobiCyclicD 2 2 4 z k = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := jacobiCyclicArg_two_four k z
  have hn := hreg2 1
  have hnw := hreg2 2
  have hn3 := hreg2 3
  have hn4 := hreg2 4
  rw [a1] at hn; rw [a2] at hnw; rw [a3] at hn3; rw [a4] at hn4
  have hd := jacobiPQ_ne_zero (by decide) (isJacobiRegular_d_of_n_add_completeEllipticK hk hn3) hn
  have hdw := jacobiPQ_ne_zero (by decide) (isJacobiRegular_d_of_n_add_completeEllipticK hk hn4) hnw
  obtain ⟨v1, v2, v3⟩ := jacobiSnCnDnk_add_completeEllipticK hk hn
  obtain ⟨w1, w2, w3⟩ := jacobiSnCnDnk_add_completeEllipticK hk hnw
  simp only [jacobiCyclicS, jacobiCyclicC, jacobiCyclicD, a1, a2, a3, a4, v1, v2, v3, w1, w2, w3]
  change jacobiDn z k ≠ 0 at hd
  change jacobiDn _ k ≠ 0 at hdw
  generalize z + completeEllipticK k / 2 = w at *
  constructor <;> field_simp <;> ring

/-- DLMF 22.9.20: cyclic identity (two points, rank 4 (both signs)), at points where
the functions are finite. -/
@[dlmf 22.9.E20]
theorem jacobiCyclicD_cube_mul_two_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 2 z k) k) :
    jacobiCyclicD 2 1 2 z k ^ 3 * jacobiCyclicD 2 2 2 z k + jacobiCyclicD 2 2 2 z k ^ 3 *
      jacobiCyclicD 2 1 2 z k = jacobiComodulus k * (jacobiCyclicD 2 1 2 z k ^ 2 +
        jacobiCyclicD 2 2 2 z k ^ 2) ∧
    jacobiCyclicD 2 1 2 z k ^ 3 * jacobiCyclicD 2 2 2 z k - jacobiCyclicD 2 2 2 z k ^ 3 *
      jacobiCyclicD 2 1 2 z k = jacobiComodulus k * (jacobiCyclicD 2 1 2 z k ^ 2 -
        jacobiCyclicD 2 2 2 z k ^ 2) := by
  obtain ⟨a1, a2⟩ := jacobiCyclicArg_two_two k z
  have hn := hreg2 1
  have hn2 := hreg2 2
  rw [a1] at hn; rw [a2] at hn2
  have hd := jacobiPQ_ne_zero (by decide) (isJacobiRegular_d_of_n_add_completeEllipticK hk hn2) hn
  obtain ⟨v1, v2, v3⟩ := jacobiSnCnDnk_add_completeEllipticK hk hn
  simp only [jacobiCyclicD, a1, a2, v3]
  change jacobiDn z k ≠ 0 at hd
  constructor <;> field_simp

/-- DLMF 22.9.21: cyclic identity (two points, rank 4), at points where the functions
are finite. -/
@[dlmf 22.9.E21]
theorem jacobiCyclicC_mul_S_mul_C_mul_S_two_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 2 z k) k) :
    k ^ 2 * jacobiCyclicC 2 1 2 z k * jacobiCyclicS 2 1 2 z k * jacobiCyclicC 2 2 2 z k *
      jacobiCyclicS 2 2 2 z k = jacobiComodulus k * (1 - jacobiCyclicS 2 1 2 z k ^ 2 -
        jacobiCyclicS 2 2 2 z k ^ 2) := by
  obtain ⟨a1, a2⟩ := jacobiCyclicArg_two_two k z
  have hn := hreg2 1
  have hn2 := hreg2 2
  rw [a1] at hn; rw [a2] at hn2
  have hd := jacobiPQ_ne_zero (by decide) (isJacobiRegular_d_of_n_add_completeEllipticK hk hn2) hn
  obtain ⟨v1, v2, v3⟩ := jacobiSnCnDnk_add_completeEllipticK hk hn
  obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
  have hkp := jacobiComodulus_sq k
  simp only [jacobiCyclicS, jacobiCyclicC, a1, a2, v1, v2]
  change jacobiDn z k ≠ 0 at hd
  field_simp
  linear_combination jacobiComodulus k * jacobiDn z k ^ 2 * h1 -
    jacobiComodulus k * jacobiCn z k ^ 2 * h2

end DLMF.JacobiElliptic
end
end
