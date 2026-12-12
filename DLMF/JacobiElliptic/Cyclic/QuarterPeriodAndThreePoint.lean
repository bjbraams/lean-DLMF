/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
  -/
module

public import DLMF.JacobiElliptic.Basic.Definitions
import DLMF.JacobiElliptic.ElementaryIdentities
import DLMF.JacobiElliptic.Addition.SymmetricAndThreePoint

/-!
# Quarter-period data and Jacobi three-point identities

The notation of DLMF 22.9.1–22.9.7 for the cyclic identities, the shifts by `K` and the
cyclic points at multiples of `2K/3`, and the cyclic identities DLMF 22.9.8–22.9.13.

## Main definitions

* `jacobiCyclicArg`: the cyclic argument `z + N p⁻¹ (m - 1) K(k)` (`N = 2` or `4`).
* `jacobiCyclicS`, `jacobiCyclicC`, `jacobiCyclicD`: `s_{m,p}^{(N)}`, `c_{m,p}^{(N)}`,
  `d_{m,p}^{(N)}` (DLMF 22.9.1–22.9.6).
* `jacobiCyclicKappa`: `κ = dn(2K/3, k)` (DLMF 22.9.7).

## Main results

* `jacobiSnCnDnk_add_completeEllipticK`: the values at `z + K` in terms of `sn, cn, dn` at `z`.
* `jacobiCyclicS_pairwise_sum_three_points`, `jacobiCyclicC_pairwise_sum_three_points`,
  `jacobiCyclicD_pairwise_sum_three_points`:
  DLMF 22.9.8–22.9.10.
* `jacobiCyclicD_sq_mul_two_points`, `jacobiCyclicC_mul_S_mul_D_two_points`: DLMF 22.9.11 and
  22.9.12.
* `jacobiCyclicS_triple_prod_three_points`: DLMF 22.9.13.
  -/

public section

open Complex DLMF.Elliptic

open scoped Real

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

/-- The cyclic argument `z + N p⁻¹ (m - 1) K(k)` of DLMF 22.9.1–22.9.6 (`N = 2` or `4`). -/
@[expose,
  dlmf 22.9.E1, dlmf 22.9.E4]
def jacobiCyclicArg (N m p : ℕ) (z k : ℂ) : ℂ := z + N * ((m : ℂ) - 1) / p * completeEllipticK k

/-- The defining equation of `jacobiCyclicArg`. -/
theorem jacobiCyclicArg_def (N m p : ℕ) (z k : ℂ) :
    jacobiCyclicArg N m p z k = z + N * ((m : ℂ) - 1) / p * completeEllipticK k := rfl

/-- `s_{m,p}^{(N)} = sn(z + N p⁻¹(m - 1)K, k)` (DLMF 22.9.1, 22.9.4). -/
@[expose,
  dlmf 22.9.E1, dlmf 22.9.E4]
def jacobiCyclicS (N m p : ℕ) (z k : ℂ) : ℂ := jacobiSn (jacobiCyclicArg N m p z k) k

/-- The defining equation of `jacobiCyclicS`. -/
theorem jacobiCyclicS_def (N m p : ℕ) (z k : ℂ) :
    jacobiCyclicS N m p z k = jacobiSn (jacobiCyclicArg N m p z k) k := rfl

/-- `c_{m,p}^{(N)} = cn(z + N p⁻¹(m - 1)K, k)` (DLMF 22.9.2, 22.9.5). -/
@[expose,
  dlmf 22.9.E2, dlmf 22.9.E5]
def jacobiCyclicC (N m p : ℕ) (z k : ℂ) : ℂ := jacobiCn (jacobiCyclicArg N m p z k) k

/-- The defining equation of `jacobiCyclicC`. -/
theorem jacobiCyclicC_def (N m p : ℕ) (z k : ℂ) :
    jacobiCyclicC N m p z k = jacobiCn (jacobiCyclicArg N m p z k) k := rfl

/-- `d_{m,p}^{(N)} = dn(z + N p⁻¹(m - 1)K, k)` (DLMF 22.9.3, 22.9.6). -/
@[expose,
  dlmf 22.9.E3, dlmf 22.9.E6]
def jacobiCyclicD (N m p : ℕ) (z k : ℂ) : ℂ := jacobiDn (jacobiCyclicArg N m p z k) k

/-- The defining equation of `jacobiCyclicD`. -/
theorem jacobiCyclicD_def (N m p : ℕ) (z k : ℂ) :
    jacobiCyclicD N m p z k = jacobiDn (jacobiCyclicArg N m p z k) k := rfl

/-- `κ = dn(2K/3, k)` (DLMF 22.9.7). -/
@[expose,
  dlmf 22.9.E7]
def jacobiCyclicKappa (k : ℂ) : ℂ := jacobiDn (2 * completeEllipticK k / 3) k

/-- The defining equation of `jacobiCyclicKappa`. -/
theorem jacobiCyclicKappa_def (k : ℂ) :
    jacobiCyclicKappa k = jacobiDn (2 * completeEllipticK k / 3) k := rfl

/-! ### Helpers (quarter-period shifts and the points `2K/3`, `4K/3`) -/

/-- If the letter `n` is regular at `z + K`, then the letter `d` is regular at `z`, for
`k ∈ jacobiModulusDomain` (DLMF Table 22.4.3). -/
lemma isJacobiRegular_d_of_n_add_completeEllipticK {k : ℂ} (hk : k ∈ jacobiModulusDomain) {z : ℂ}
    (h : IsJacobiRegular .n (z + completeEllipticK k) k) : IsJacobiRegular .d z k :=
  (isJacobiRegular_add_completeEllipticK_iff hk .n z).1 h

/-- Values at `z + K` in terms of `sn, cn, dn` at `z` (`dn z ≠ 0`). -/
lemma jacobiSnCnDnk_add_completeEllipticK {k : ℂ} (hk : k ∈ jacobiModulusDomain) {z : ℂ}
    (hn : IsJacobiRegular .n z k) :
    jacobiSn (z + completeEllipticK k) k = jacobiCn z k / jacobiDn z k ∧
    jacobiCn (z + completeEllipticK k) k =
      -jacobiComodulus k * (jacobiSn z k / jacobiDn z k) ∧
    jacobiDn (z + completeEllipticK k) k = jacobiComodulus k * (1 / jacobiDn z k) := by
  obtain ⟨-, -, -, -, -, -, e7, e8, e9⟩ := jacobiPQ_eq_div_of_regular_n hn
  refine ⟨?_, ?_, ?_⟩
  · rw [(jacobiSn_shift hk z).1, e8]
  · rw [(jacobiCn_shift hk z).1, e7]
  · rw [(jacobiDn_shift hk z).1, e9]

/-- The cyclic arguments for `m = 2` and step `2` are `z` and `z + K`. -/
lemma jacobiCyclicArg_two_two (k z : ℂ) : jacobiCyclicArg 2 1 2 z k = z ∧
    jacobiCyclicArg 2 2 2 z k = z + completeEllipticK k := by
  constructor <;> (simp only [jacobiCyclicArg]; push_cast; ring)

/-- The cyclic arguments for `m = 2` and step `4` are `z`, `z + K/2`, `z + K` and `z + 3K/2`. -/
lemma jacobiCyclicArg_two_four (k z : ℂ) : jacobiCyclicArg 2 1 4 z k = z ∧
    jacobiCyclicArg 2 2 4 z k = z + completeEllipticK k / 2 ∧
    jacobiCyclicArg 2 3 4 z k = z + completeEllipticK k ∧
    jacobiCyclicArg 2 4 4 z k = (z + completeEllipticK k / 2) + completeEllipticK k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [jacobiCyclicArg]; push_cast; ring)

/-- The three cyclic points `z, z + 4K/3, z + 8K/3` (`N = 4`, `p = 3`). -/
lemma jacobiCyclicArg_four_three_values {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg4 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 4 m 3 z k) k) :
    let s := jacobiSn z k; let c := jacobiCn z k; let d := jacobiDn z k
    let a := 2 * completeEllipticK k / 3
    let sa := jacobiSn a k; let ca := jacobiCn a k; let κ := jacobiDn a k
    let D := 1 - k ^ 2 * s ^ 2 * sa ^ 2
    IsJacobiRegular .n z k ∧ D ≠ 0 ∧
    jacobiCyclicS 4 1 3 z k = s ∧ jacobiCyclicC 4 1 3 z k = c ∧ jacobiCyclicD 4 1 3 z k = d ∧
    jacobiCyclicS 4 2 3 z k = (-s * ca * κ + sa * c * d) / D ∧
    jacobiCyclicC 4 2 3 z k = (-c * ca - s * d * sa * κ) / D ∧
    jacobiCyclicD 4 2 3 z k = (d * κ + k ^ 2 * s * c * sa * ca) / D ∧
    jacobiCyclicS 4 3 3 z k = (-s * ca * κ - sa * c * d) / D ∧
    jacobiCyclicC 4 3 3 z k = (-c * ca + s * d * sa * κ) / D ∧
    jacobiCyclicD 4 3 3 z k = (d * κ - k ^ 2 * s * c * sa * ca) / D := by
  intro s c d a sa ca κ D
  obtain ⟨-, hnb, -, vs, vc, vd, -⟩ := jacobiSnCnDnk_two_mul_completeEllipticK_div_three hk
  set b := 4 * completeEllipticK k / 3 with hb
  have g1 : jacobiCyclicArg 4 1 3 z k = z := by simp only [jacobiCyclicArg]; push_cast; ring
  have g2 : jacobiCyclicArg 4 2 3 z k = z + b := by simp only [jacobiCyclicArg, b]; push_cast; ring
  have g3 : jacobiCyclicArg 4 3 3 z k = z - b + 2 * completeEllipticK k + 2 *
      completeEllipticK k := by
    simp only [jacobiCyclicArg, b]; push_cast; ring
  have hn := hreg4 1; have hp := hreg4 2; have hm := hreg4 3
  rw [g1] at hn; rw [g2] at hp;
      rw [g3, isJacobiRegular_n_add_two_mul_completeEllipticK_iff hk,
      isJacobiRegular_n_add_two_mul_completeEllipticK_iff hk] at hm
  obtain ⟨hD, e1, e2, e3, e4, e5, e6⟩ := jacobiSnCnDnk_add_sub hk hn hnb hp hm
  simp only [vs, vc, vd] at hD e1 e2 e3 e4 e5 e6
  have s4 : ∀ w, jacobiSn (w + 2 * completeEllipticK k + 2 * completeEllipticK k) k =
      jacobiSn w k := by
    intro w; rw [(jacobiSn_shift hk _).2.2.2.1, (jacobiSn_shift hk _).2.2.2.1, neg_neg]
  have c4 : ∀ w, jacobiCn (w + 2 * completeEllipticK k + 2 * completeEllipticK k) k =
      jacobiCn w k := by
    intro w; rw [(jacobiCn_shift hk _).2.2.2.1, (jacobiCn_shift hk _).2.2.2.1, neg_neg]
  have d4 : ∀ w, jacobiDn (w + 2 * completeEllipticK k + 2 * completeEllipticK k) k =
      jacobiDn w k := by
    intro w; rw [(jacobiDn_shift hk _).2.2.2.1, (jacobiDn_shift hk _).2.2.2.1]
  refine ⟨hn, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [jacobiCyclicS, g1, s]
  · simp only [jacobiCyclicC, g1, c]
  · simp only [jacobiCyclicD, g1, d]
  · rw [jacobiCyclicS, g2, e1]; ring
  · rw [jacobiCyclicC, g2, e2]; ring
  · rw [jacobiCyclicD, g2, e3]; ring
  · rw [jacobiCyclicS, g3, s4, e4]; ring
  · rw [jacobiCyclicC, g3, c4, e5]; ring
  · rw [jacobiCyclicD, g3, d4, e6]; ring

/-- The three cyclic points `z, z + 2K/3, z + 4K/3` (`N = 2`, `p = 3`). -/
lemma jacobiCyclicArg_two_three_values {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 3 z k) k) :
    let s := jacobiSn z k; let c := jacobiCn z k; let d := jacobiDn z k
    let a := 2 * completeEllipticK k / 3
    let sa := jacobiSn a k; let ca := jacobiCn a k; let κ := jacobiDn a k
    let D := 1 - k ^ 2 * s ^ 2 * sa ^ 2
    IsJacobiRegular .n z k ∧ D ≠ 0 ∧
    jacobiCyclicS 2 1 3 z k = s ∧ jacobiCyclicC 2 1 3 z k = c ∧ jacobiCyclicD 2 1 3 z k = d ∧
    jacobiCyclicS 2 2 3 z k = (s * ca * κ + sa * c * d) / D ∧
    jacobiCyclicC 2 2 3 z k = (c * ca - s * d * sa * κ) / D ∧
    jacobiCyclicD 2 2 3 z k = (d * κ - k ^ 2 * s * c * sa * ca) / D ∧
    jacobiCyclicS 2 3 3 z k = -((s * ca * κ - sa * c * d) / D) ∧
    jacobiCyclicC 2 3 3 z k = -((c * ca + s * d * sa * κ) / D) ∧
    jacobiCyclicD 2 3 3 z k = (d * κ + k ^ 2 * s * c * sa * ca) / D := by
  intro s c d a sa ca κ D
  obtain ⟨hna, -⟩ := jacobiSnCnDnk_two_mul_completeEllipticK_div_three hk
  have g1 : jacobiCyclicArg 2 1 3 z k = z := by simp only [jacobiCyclicArg]; push_cast; ring
  have g2 : jacobiCyclicArg 2 2 3 z k = z + a := by simp only [jacobiCyclicArg, a]; push_cast; ring
  have g3 : jacobiCyclicArg 2 3 3 z k = z - a + 2 * completeEllipticK k := by
    simp only [jacobiCyclicArg, a]; push_cast; ring
  have hn := hreg2 1; have hp := hreg2 2; have hm := hreg2 3
  rw [g1] at hn; rw [g2] at hp;
      rw [g3, isJacobiRegular_n_add_two_mul_completeEllipticK_iff hk] at hm
  obtain ⟨hD, e1, e2, e3, e4, e5, e6⟩ := jacobiSnCnDnk_add_sub hk hn hna hp hm
  refine ⟨hn, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [jacobiCyclicS, g1, s]
  · simp only [jacobiCyclicC, g1, c]
  · simp only [jacobiCyclicD, g1, d]
  · rw [jacobiCyclicS, g2, e1]
  · rw [jacobiCyclicC, g2, e2]
  · rw [jacobiCyclicD, g2, e3]
  · rw [jacobiCyclicS, g3, (jacobiSn_shift hk _).2.2.2.1, e4]
  · rw [jacobiCyclicC, g3, (jacobiCn_shift hk _).2.2.2.1, e5]
  · rw [jacobiCyclicD, g3, (jacobiDn_shift hk _).2.2.2.1, e6]

/-- DLMF 22.9.8: cyclic identity (three points, rank 2), at points where the functions
are finite. -/
@[dlmf 22.9.E7, dlmf 22.9.E8]
theorem jacobiCyclicS_pairwise_sum_three_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg4 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 4 m 3 z k) k) :
    jacobiCyclicS 4 1 3 z k * jacobiCyclicS 4 2 3 z k + jacobiCyclicS 4 2 3 z k *
      jacobiCyclicS 4 3 3 z k + jacobiCyclicS 4 3 3 z k * jacobiCyclicS 4 1 3 z k =
        (jacobiCyclicKappa k ^ 2 - 1) / k ^ 2 := by
  have V := jacobiCyclicArg_four_three_values hk z hreg4
  have W := jacobiSnCnDnk_two_mul_completeEllipticK_div_three hk
  simp only at V W
  obtain ⟨hn, hD, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := V
  obtain ⟨hna, -, hsa, -, -, -, -, E1, E2⟩ := W
  obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
  obtain ⟨ha1, ha2⟩ := jacobi_sq_sum hk hna
  have hκ := jacobiDn_two_mul_completeEllipticK_div_three_ne_zero hk
  have hk0 : k ≠ 0 := ne_zero_of_mem_jacobiModulusDomain hk
  simp only [jacobiCyclicKappa, e1, e4, e7]
  generalize jacobiSn z k = s at *
  generalize jacobiCn z k = c at *
  generalize jacobiDn z k = d at *
  generalize jacobiSn (2 * completeEllipticK k / 3) k = sa at *
  generalize jacobiCn (2 * completeEllipticK k / 3) k = ca at *
  generalize jacobiDn (2 * completeEllipticK k / 3) k = κ at *
  generalize hDdef : 1 - k ^ 2 * s ^ 2 * sa ^ 2 = D at hD ⊢
  have hE : 1 - κ ^ 2 ≠ 0 := by
    intro h; apply hsa; have : k ^ 2 * sa ^ 2 = 0 := by linear_combination ha2 + h
    simpa [hk0] using this
  have hF : 1 + κ ≠ 0 := by
    intro h; apply hE; have : κ = -1 := by linear_combination h
    rw [this]; ring
  have hX := mul_inv_cancel₀ hκ
  generalize κ⁻¹ = X at hX
  field_simp
  linear_combination (d ^ 2 * ca ^ 2 * k ^ 2 - d ^ 2 * k ^ 2) * h1 + (-d ^ 2 * ca ^ 3 * κ
      - 1 / 2 * ca ^ 4 * κ ^ 2 - 1 / 2 * ca ^ 4 * κ * X - d ^ 2 * ca ^ 3 + d ^ 2 * ca ^ 2 * κ
      - ca ^ 4 * κ - ca ^ 2 * κ ^ 2 * D - ca ^ 2 * κ * D * X + d ^ 2 * ca * κ + 3 / 2 * ca ^ 3 * κ
      + ca ^ 2 * κ ^ 2 + ca ^ 3 * X + d ^ 2 * ca + 5 / 2 * ca ^ 3 - d ^ 2 * κ - 1 / 2 * ca ^ 2 * κ
      + 2 * ca ^ 2 * D - 2 * ca * κ * D + κ ^ 2 * D + κ * D * X - 1 / 2 * ca ^ 2 - 3 / 2 * ca * κ
      + 1 / 2 * κ ^ 2 - ca * X + 1 / 2 * κ * X - 5 / 2 * ca + 3 / 2 * κ - 2 * D + 1 / 2) * h2
      + (-1 / 2 * d ^ 4 * sa ^ 2 * ca * k ^ 2 * X - 1 / 2 * d ^ 2 * sa ^ 2 * ca * k ^ 4 * X
      - 1 / 2 * d ^ 2 * sa ^ 2 * k ^ 4 * X ^ 2 + 1 / 2 * d ^ 4 * sa ^ 2 * k ^ 2 * X
      + 1 / 2 * d ^ 2 * sa ^ 2 * ca * κ * k ^ 2 * X - 1 / 2 * d ^ 2 * sa ^ 2 * k ^ 4 * X
      + s ^ 2 * d ^ 2 * ca * κ * k ^ 2 + 1 / 2 * d ^ 2 * sa ^ 2 * ca * κ * k ^ 2
      + 1 / 2 * s ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2 + 1 / 2 * d ^ 4 * ca * κ ^ 2 * X
      + 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 3 * X + 3 / 4 * d ^ 2 * sa ^ 2 * ca * k ^ 2 * X
      + 1 / 2 * s ^ 2 * ca ^ 2 * κ * k ^ 2 * X - 1 / 2 * d ^ 2 * ca * κ ^ 2 * k ^ 2 * X
      - 1 / 2 * d ^ 2 * sa ^ 2 * k ^ 2 * D * X - 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * D * X
      + 1 / 2 * d ^ 2 * κ ^ 2 * k ^ 2 * X ^ 2 + s ^ 2 * d ^ 2 * ca * k ^ 2
      - s ^ 2 * d ^ 2 * κ * k ^ 2 + s ^ 2 * ca ^ 2 * κ * k ^ 2 - 3 / 2 * d ^ 2 * sa ^ 2 * k ^ 2 * D
      - 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * D + s ^ 2 * κ ^ 2 * k ^ 2 * D - 1 / 2 * d ^ 4 * κ ^ 2 * X
      - 1 / 2 * d ^ 2 * ca * κ ^ 3 * X - 3 / 4 * d ^ 2 * sa ^ 2 * k ^ 2 * X
      - 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * X - 1 / 2 * d ^ 2 * κ ^ 2 * k ^ 2 * X
      + d ^ 2 * κ ^ 3 * D * X - 1 / 4 * sa ^ 2 * ca * k ^ 2 * D * X + s ^ 2 * κ * k ^ 2 * D * X
      - 1 / 4 * sa ^ 2 * κ * k ^ 2 * D * X + 1 / 2 * sa ^ 2 * k ^ 2 * D * X ^ 2
      + 1 / 2 * d ^ 2 * ca * κ ^ 3 - s ^ 2 * d ^ 2 * k ^ 2 - c ^ 2 * d ^ 2 * k ^ 2
      - 3 / 2 * s ^ 2 * ca * κ * k ^ 2 - 1 / 4 * sa ^ 2 * ca * κ * k ^ 2
      + 1 / 2 * s ^ 2 * κ ^ 2 * k ^ 2 - 1 / 4 * sa ^ 2 * ca * k ^ 2 * D
      - 1 / 4 * sa ^ 2 * κ * k ^ 2 * D - 7 / 4 * d ^ 2 * ca * κ ^ 2 * X + 1 / 2 * d ^ 2 * κ ^ 3 * X
      - 1 / 2 * ca ^ 2 * κ ^ 3 * X - s ^ 2 * ca * k ^ 2 * X + d ^ 2 * ca * k ^ 2 * X
      + 1 / 2 * s ^ 2 * κ * k ^ 2 * X - 1 / 4 * sa ^ 2 * κ * k ^ 2 * X
      + 1 / 2 * d ^ 2 * κ ^ 2 * D * X + 1 / 4 * ca * κ ^ 3 * D * X + 5 / 4 * sa ^ 2 * k ^ 2 * D * X
      - 5 / 2 * s ^ 2 * ca * k ^ 2 + d ^ 2 * ca * k ^ 2 + 1 / 4 * sa ^ 2 * ca * k ^ 2
      + 3 / 2 * s ^ 2 * κ * k ^ 2 - 1 / 4 * sa ^ 2 * κ * k ^ 2 - 3 / 2 * d ^ 2 * κ ^ 2 * D
      - 1 / 4 * ca * κ ^ 3 * D - 2 * s ^ 2 * k ^ 2 * D + 7 / 4 * sa ^ 2 * k ^ 2 * D
      + 3 / 4 * d ^ 2 * κ ^ 2 * X + 1 / 4 * ca * κ ^ 3 * X + 1 / 4 * ca * κ ^ 2 * D * X
      - 3 / 4 * κ ^ 3 * D * X - 1 / 2 * κ ^ 2 * D * X ^ 2 - 1 / 4 * ca * κ ^ 3
      + 1 / 2 * s ^ 2 * k ^ 2 - 1 / 4 * sa ^ 2 * k ^ 2 - 1 / 4 * ca * κ ^ 2 * D - 1 / 4 * κ ^ 3 * D
      + ca * κ ^ 2 * X - 1 / 4 * κ ^ 3 * X - 1 / 4 * κ ^ 2 * D * X + 1 / 4 * ca * κ ^ 2
      - 1 / 4 * κ ^ 3 + 7 / 4 * κ ^ 2 * D - 1 / 4 * κ ^ 2) * ha1 + (1 / 2 * d ^ 4 * ca ^ 3 * X
      + 1 / 2 * d ^ 2 * ca ^ 3 * k ^ 2 * X + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X ^ 2
      - 1 / 2 * d ^ 4 * ca ^ 2 * X - 1 / 2 * d ^ 2 * ca ^ 3 * κ * X
      + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X - 1 / 2 * d ^ 2 * ca ^ 3 * κ - 1 / 2 * d ^ 4 * ca * X
      - 3 / 4 * d ^ 2 * ca ^ 3 * X - 1 / 2 * d ^ 2 * ca * k ^ 2 * X + 1 / 2 * d ^ 2 * ca ^ 2 * D * X
      + 1 / 4 * ca ^ 3 * κ * D * X - 1 / 2 * d ^ 2 * k ^ 2 * X ^ 2 + 3 / 2 * d ^ 2 * ca ^ 2 * D
      + 1 / 4 * ca ^ 3 * κ * D + 1 / 2 * d ^ 4 * X + 3 / 4 * d ^ 2 * ca ^ 2 * X
      + 1 / 2 * d ^ 2 * ca * κ * X + 1 / 4 * ca ^ 3 * κ * X - 1 / 2 * d ^ 2 * k ^ 2 * X
      + 1 / 4 * ca ^ 3 * D * X + 1 / 4 * ca ^ 2 * κ * D * X - 1 / 2 * ca ^ 2 * D * X ^ 2
      + 1 / 2 * d ^ 2 * ca * κ + 1 / 4 * ca ^ 3 * κ + 1 / 4 * ca ^ 3 * D + 1 / 4 * ca ^ 2 * κ * D
      - 1 / 4 * d ^ 2 * ca * X + 1 / 4 * ca ^ 2 * κ * X - 1 / 2 * d ^ 2 * D * X
      - 5 / 4 * ca ^ 2 * D * X - 1 / 4 * ca * κ * D * X - d ^ 2 * ca - 1 / 4 * ca ^ 3
      + 1 / 4 * ca ^ 2 * κ - 3 / 2 * d ^ 2 * D - 7 / 4 * ca ^ 2 * D - 1 / 4 * ca * κ * D
      - 3 / 4 * d ^ 2 * X - 1 / 4 * ca * κ * X - 1 / 4 * ca * D * X - 1 / 4 * κ * D * X
      + 1 / 2 * D * X ^ 2 + 1 / 4 * ca ^ 2 - 1 / 4 * ca * κ - 1 / 4 * ca * D - 1 / 4 * κ * D
      - 1 / 4 * κ * X + 5 / 4 * D * X + 1 / 4 * ca - 1 / 4 * κ + 7 / 4 * D - 1 / 4) * ha2
      + (-1 / 2 * d ^ 4 * ca * X - 1 / 2 * d ^ 2 * ca * k ^ 2 * X - 1 / 2 * d ^ 2 * k ^ 2 * X ^ 2
      + 1 / 2 * d ^ 4 * X + 1 / 2 * d ^ 2 * ca * κ * X - 1 / 2 * d ^ 2 * k ^ 2 * X
      + 1 / 2 * d ^ 2 * ca * κ + 3 / 4 * d ^ 2 * ca * X - 1 / 2 * d ^ 2 * D * X
      - 1 / 4 * ca * κ * D * X - 3 / 2 * d ^ 2 * D - 1 / 4 * ca * κ * D - 3 / 4 * d ^ 2 * X
      - 1 / 4 * ca * κ * X - 1 / 4 * ca * D * X - 1 / 4 * κ * D * X + 1 / 2 * D * X ^ 2
      - 1 / 4 * ca * κ - 1 / 4 * ca * D - 1 / 4 * κ * D - 1 / 4 * κ * X + 5 / 4 * D * X + 1 / 4 * ca
      - 1 / 4 * κ + 7 / 4 * D - 1 / 4) * E1 + (1 / 2 * d ^ 4 * ca * X
      + 1 / 2 * d ^ 2 * ca ^ 2 * κ * X - 1 / 2 * d ^ 2 * ca * k ^ 2 * X
      + 1 / 2 * d ^ 2 * k ^ 2 * X ^ 2 - 1 / 2 * d ^ 4 * X - 1 / 2 * d ^ 2 * ca * κ * X
      - 1 / 2 * d ^ 2 * k ^ 2 * X + d ^ 2 * κ * D * X + 1 / 2 * d ^ 2 * ca * κ
      - 7 / 4 * d ^ 2 * ca * X + 1 / 2 * d ^ 2 * κ * X - 1 / 2 * ca ^ 2 * κ * X
      + 1 / 2 * d ^ 2 * D * X + 1 / 4 * ca * κ * D * X - 3 / 2 * d ^ 2 * D - 1 / 4 * ca * κ * D
      + 3 / 4 * d ^ 2 * X + 1 / 4 * ca * κ * X + 1 / 4 * ca * D * X - 3 / 4 * κ * D * X
      - 1 / 2 * D * X ^ 2 - 1 / 4 * ca * κ - 1 / 4 * ca * D - 1 / 4 * κ * D + ca * X - 1 / 4 * κ * X
      - 1 / 4 * D * X + 1 / 4 * ca - 1 / 4 * κ + 7 / 4 * D - 1 / 4) * E2 + (d ^ 2 * ca * κ
      + 1 / 2 * ca ^ 2 * κ ^ 2 + 1 / 2 * ca ^ 2 * κ * X + d ^ 2 * ca - d ^ 2 * κ + ca ^ 2 * κ
      + κ ^ 2 * D + κ * D * X - d ^ 2 - 3 / 2 * ca * κ + 1 / 2 * κ ^ 2 - ca * X + 1 / 2 * κ * X
      - 5 / 2 * ca + 3 / 2 * κ - 2 * D + 1 / 2) * hDdef + (-d ^ 4 * ca ^ 3 * κ
      - 1 / 2 * d ^ 2 * ca ^ 4 * κ ^ 2 - d ^ 2 * ca ^ 2 * κ * k ^ 2 * X - d ^ 4 * ca ^ 3
      + d ^ 4 * ca ^ 2 * κ - d ^ 2 * ca ^ 4 * κ + d ^ 2 * ca ^ 3 * κ ^ 2 + d ^ 2 * ca ^ 3 * k ^ 2
      - d ^ 2 * ca ^ 2 * κ ^ 2 * D - d ^ 2 * ca ^ 2 * k ^ 2 * X + d ^ 4 * ca * κ
      + 7 / 2 * d ^ 2 * ca ^ 3 * κ + 1 / 2 * ca ^ 4 * κ ^ 2 - d ^ 2 * ca ^ 2 * k ^ 2
      - 3 * d ^ 2 * ca ^ 2 * κ * D - 1 / 2 * ca ^ 3 * κ ^ 2 * D - d ^ 2 * ca * k ^ 2 * X
      + d ^ 2 * κ * k ^ 2 * X + d ^ 4 * ca + 7 / 2 * d ^ 2 * ca ^ 3 - d ^ 4 * κ
      - 3 / 2 * d ^ 2 * ca ^ 2 * κ + ca ^ 4 * κ - d ^ 2 * ca * κ ^ 2 - 1 / 2 * ca ^ 3 * κ ^ 2
      - d ^ 2 * ca * k ^ 2 - d ^ 2 * ca ^ 2 * D - ca ^ 3 * κ * D + d ^ 2 * κ ^ 2 * D
      + 1 / 2 * ca ^ 2 * κ ^ 2 * D + ca ^ 2 * κ * D * X - 1 / 2 * d ^ 2 * ca ^ 2
      - 3 / 2 * d ^ 2 * ca * κ - 3 / 2 * ca ^ 3 * κ + 1 / 2 * d ^ 2 * κ ^ 2 - 1 / 2 * ca ^ 2 * κ ^ 2
      + d ^ 2 * k ^ 2 - d ^ 2 * ca * D - 1 / 2 * ca ^ 3 * D + d ^ 2 * κ * D + 5 / 2 * ca ^ 2 * κ * D
      + 1 / 2 * ca * κ ^ 2 * D + ca ^ 2 * D * X - 3 / 2 * d ^ 2 * ca - 2 * ca ^ 3
      + 3 / 2 * d ^ 2 * κ + 1 / 2 * ca * κ ^ 2 - d ^ 2 * D + 3 / 2 * ca ^ 2 * D - 1 / 2 * κ ^ 2 * D
      + ca * D * X - κ * D * X - 1 / 2 * d ^ 2 + 1 / 2 * ca * κ + 5 / 2 * ca * D - 3 / 2 * κ * D
      + D ^ 2 - 1 / 2 * D) * hX

/-- DLMF 22.9.9: cyclic identity (three points, rank 2), at points where the functions
are finite. -/
@[dlmf 22.9.E7, dlmf 22.9.E9]
theorem jacobiCyclicC_pairwise_sum_three_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg4 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 4 m 3 z k) k) :
    jacobiCyclicC 4 1 3 z k * jacobiCyclicC 4 2 3 z k + jacobiCyclicC 4 2 3 z k *
      jacobiCyclicC 4 3 3 z k + jacobiCyclicC 4 3 3 z k * jacobiCyclicC 4 1 3 z k =
        -(jacobiCyclicKappa k * (jacobiCyclicKappa k + 2)) / (1 + jacobiCyclicKappa k) ^ 2 := by
  have V := jacobiCyclicArg_four_three_values hk z hreg4
  have W := jacobiSnCnDnk_two_mul_completeEllipticK_div_three hk
  simp only at V W
  obtain ⟨hn, hD, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := V
  obtain ⟨hna, -, hsa, -, -, -, -, E1, E2⟩ := W
  obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
  obtain ⟨ha1, ha2⟩ := jacobi_sq_sum hk hna
  have hκ := jacobiDn_two_mul_completeEllipticK_div_three_ne_zero hk
  have hk0 : k ≠ 0 := ne_zero_of_mem_jacobiModulusDomain hk
  simp only [jacobiCyclicKappa, e2, e5, e8]
  generalize jacobiSn z k = s at *
  generalize jacobiCn z k = c at *
  generalize jacobiDn z k = d at *
  generalize jacobiSn (2 * completeEllipticK k / 3) k = sa at *
  generalize jacobiCn (2 * completeEllipticK k / 3) k = ca at *
  generalize jacobiDn (2 * completeEllipticK k / 3) k = κ at *
  generalize hDdef : 1 - k ^ 2 * s ^ 2 * sa ^ 2 = D at hD ⊢
  have hE : 1 - κ ^ 2 ≠ 0 := by
    intro h; apply hsa; have : k ^ 2 * sa ^ 2 = 0 := by linear_combination ha2 + h
    simpa [hk0] using this
  have hF : 1 + κ ≠ 0 := by
    intro h; apply hE; have : κ = -1 := by linear_combination h
    rw [this]; ring
  have hX := mul_inv_cancel₀ hκ
  generalize κ⁻¹ = X at hX
  field_simp
  linear_combination (-d ^ 2 * ca ^ 4 * κ ^ 3 * k ^ 2 * X - 2 * d ^ 2 * ca ^ 4 * κ ^ 2 * k ^ 2 * X
      - 2 * d ^ 2 * ca ^ 4 * κ * k ^ 2 * X + 2 * d ^ 2 * ca ^ 2 * κ ^ 3 * k ^ 2 * X
      - 2 * d ^ 2 * ca ^ 4 * k ^ 2 * X + 4 * d ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X
      + d ^ 2 * ca ^ 2 * κ ^ 4 + 4 * d ^ 2 * ca ^ 2 * κ * k ^ 2 * X + ca ^ 4 * κ * k ^ 2 * X
      - d ^ 2 * κ ^ 3 * k ^ 2 * X - 2 * ca ^ 3 * κ * k ^ 2 * D * X + 2 * d ^ 2 * ca ^ 2 * κ ^ 3
      + 4 * d ^ 2 * ca ^ 2 * k ^ 2 * X + 2 * ca ^ 4 * k ^ 2 * X - 2 * d ^ 2 * κ ^ 2 * k ^ 2 * X
      - 2 * ca ^ 3 * k ^ 2 * D * X + d ^ 2 * ca ^ 2 * κ ^ 2 - d ^ 2 * κ ^ 4
      - 2 * d ^ 2 * κ * k ^ 2 * X - ca ^ 2 * κ * k ^ 2 * X - 2 * ca ^ 2 * k ^ 2 * D * X
      + 2 * ca * κ * k ^ 2 * D * X - 2 * d ^ 2 * κ ^ 3 - 2 * d ^ 2 * k ^ 2 * X
      - 2 * ca ^ 2 * k ^ 2 * X + 2 * ca * k ^ 2 * D * X - d ^ 2 * κ ^ 2 + 2 * k ^ 2 * D * X) * h1
      + (1 / 2 * ca ^ 4 * κ ^ 3 + 1 / 2 * ca ^ 4 * κ ^ 2 * X + ca ^ 4 * κ ^ 2 - 2 * ca ^ 4 * κ * D
      - 2 * ca ^ 4 * D * X - ca ^ 2 * κ ^ 3 - 4 * ca ^ 4 * D + 3 * ca ^ 3 * κ * D
      + ca ^ 2 * κ ^ 2 * D - 2 * c ^ 2 * ca ^ 2 * X - ca ^ 2 * κ ^ 2 * X + ca ^ 2 * κ * D * X
      - 2 * c ^ 2 * ca ^ 2 - 3 / 2 * ca ^ 3 * κ - 2 * ca ^ 2 * κ ^ 2 + 3 * ca ^ 3 * D
      + 3 * ca ^ 2 * κ * D + 4 * ca ^ 2 * D * X - 3 / 2 * ca ^ 3 + 1 / 2 * κ ^ 3 + 5 * ca ^ 2 * D
      - 3 * ca * κ * D - κ ^ 2 * D + 2 * c ^ 2 * X + 1 / 2 * κ ^ 2 * X - κ * D * X + 2 * c ^ 2
      + 3 / 2 * ca * κ + κ ^ 2 - 3 * ca * D - κ * D - 2 * D * X + 3 / 2 * ca - D) * h2
      + (s ^ 2 * d ^ 2 * ca ^ 2 * κ ^ 3 * k ^ 2 * X + c ^ 2 * d ^ 2 * ca ^ 2 * κ ^ 3 * k ^ 2 * X
      + 2 * s ^ 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X
      + 2 * c ^ 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X + c ^ 2 * d ^ 2 * sa ^ 2 * ca * k ^ 2 * X ^ 2
      + c ^ 2 * d ^ 2 * sa ^ 2 * ca * k ^ 2 * X + 2 * s ^ 2 * d ^ 2 * ca ^ 2 * κ * k ^ 2 * X
      + 2 * c ^ 2 * d ^ 2 * ca ^ 2 * κ * k ^ 2 * X - s ^ 2 * d ^ 2 * κ ^ 3 * k ^ 2 * X
      - c ^ 2 * d ^ 2 * κ ^ 3 * k ^ 2 * X - d ^ 2 * ca ^ 2 * κ ^ 3 * k ^ 2 * X
      - 1 / 2 * d ^ 2 * sa ^ 2 * ca * κ * k ^ 2 * D * X - 1 / 4 * sa ^ 2 * ca * k ^ 4 * D * X ^ 2
      - 1 / 2 * s ^ 2 * ca ^ 2 * κ ^ 3 * k ^ 2 - 1 / 2 * d ^ 2 * sa ^ 2 * ca * κ * k ^ 2 * D
      - 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 4 * X + c ^ 2 * d ^ 2 * sa ^ 2 * k ^ 2 * X
      + 2 * s ^ 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X + 2 * c ^ 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X
      - 2 * s ^ 2 * d ^ 2 * κ ^ 2 * k ^ 2 * X - 2 * c ^ 2 * d ^ 2 * κ ^ 2 * k ^ 2 * X
      - 1 / 2 * s ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X - 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X
      + d ^ 2 * sa ^ 2 * ca * k ^ 2 * D * X - 1 / 2 * d ^ 2 * sa ^ 2 * κ * k ^ 2 * D * X
      - 1 / 2 * sa ^ 2 * ca * k ^ 4 * D * X - c ^ 2 * d ^ 2 * ca * κ ^ 2 * X ^ 2
      - c ^ 2 * sa ^ 2 * ca * k ^ 2 * X ^ 2 + 1 / 4 * sa ^ 2 * ca * k ^ 4 * X ^ 2
      + c ^ 2 * sa ^ 2 * k ^ 2 * D * X ^ 2 - 1 / 4 * sa ^ 2 * k ^ 4 * D * X ^ 2
      - sa ^ 2 * ca * k ^ 2 * D ^ 2 * X ^ 2 - s ^ 2 * d ^ 2 * κ ^ 4 - s ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2
      - 1 / 2 * d ^ 2 * sa ^ 2 * ca * k ^ 2 * D - 1 / 2 * d ^ 2 * sa ^ 2 * κ * k ^ 2 * D
      + 2 * s ^ 2 * ca ^ 2 * κ * k ^ 2 * D + c ^ 2 * d ^ 2 * ca * κ ^ 2 * X
      - c ^ 2 * sa ^ 2 * ca * k ^ 2 * X - 2 * s ^ 2 * d ^ 2 * κ * k ^ 2 * X
      - 2 * c ^ 2 * d ^ 2 * κ * k ^ 2 * X - s ^ 2 * ca ^ 2 * κ * k ^ 2 * X
      - c ^ 2 * ca ^ 2 * κ * k ^ 2 * X - 2 * d ^ 2 * ca ^ 2 * κ * k ^ 2 * X
      + d ^ 2 * κ ^ 3 * k ^ 2 * X + 1 / 2 * sa ^ 2 * ca * k ^ 4 * X
      + 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * D * X + 1 / 2 * d ^ 2 * ca * κ ^ 3 * D * X
      + 2 * c ^ 2 * sa ^ 2 * k ^ 2 * D * X - 3 / 2 * d ^ 2 * sa ^ 2 * k ^ 2 * D * X
      + 2 * s ^ 2 * ca ^ 2 * k ^ 2 * D * X + 2 * s ^ 2 * ca * κ * k ^ 2 * D * X
      + 2 * c ^ 2 * ca * κ * k ^ 2 * D * X - 1 / 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * D * X
      - 1 / 2 * sa ^ 2 * k ^ 4 * D * X - 2 * sa ^ 2 * ca * k ^ 2 * D ^ 2 * X
      + 1 / 4 * sa ^ 2 * k ^ 4 * X ^ 2 + 5 / 4 * sa ^ 2 * ca * k ^ 2 * D * X ^ 2
      + 1 / 4 * ca * κ ^ 2 * k ^ 2 * D * X ^ 2 - sa ^ 2 * k ^ 2 * D ^ 2 * X ^ 2
      - 2 * s ^ 2 * d ^ 2 * κ ^ 3 + 3 / 4 * d ^ 2 * sa ^ 2 * ca * k ^ 2
      + 1 / 2 * s ^ 2 * κ ^ 3 * k ^ 2 - 1 / 2 * d ^ 2 * ca * κ ^ 3 * D + c ^ 2 * sa ^ 2 * k ^ 2 * D
      + 4 * s ^ 2 * ca ^ 2 * k ^ 2 * D - 3 * s ^ 2 * ca * κ * k ^ 2 * D - s ^ 2 * κ ^ 2 * k ^ 2 * D
      - sa ^ 2 * ca * k ^ 2 * D ^ 2 + c ^ 2 * d ^ 2 * κ ^ 2 * X + 1 / 2 * d ^ 2 * κ ^ 4 * X
      + 1 / 2 * ca ^ 2 * κ ^ 4 * X + 2 * s ^ 2 * c ^ 2 * k ^ 2 * X - 2 * s ^ 2 * d ^ 2 * k ^ 2 * X
      - 2 * c ^ 2 * d ^ 2 * k ^ 2 * X - c ^ 2 * sa ^ 2 * k ^ 2 * X
      + 3 / 4 * d ^ 2 * sa ^ 2 * k ^ 2 * X - 2 * s ^ 2 * ca ^ 2 * k ^ 2 * X
      - 2 * c ^ 2 * ca ^ 2 * k ^ 2 * X - 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X
      + 1 / 2 * s ^ 2 * κ ^ 2 * k ^ 2 * X + 2 * d ^ 2 * κ ^ 2 * k ^ 2 * X
      + 1 / 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X + 1 / 2 * sa ^ 2 * k ^ 4 * X - d ^ 2 * ca * κ ^ 2 * D * X
      - 1 / 2 * d ^ 2 * κ ^ 3 * D * X + 2 * s ^ 2 * ca * k ^ 2 * D * X
      + 2 * c ^ 2 * ca * k ^ 2 * D * X + sa ^ 2 * ca * k ^ 2 * D * X - s ^ 2 * κ * k ^ 2 * D * X
      + 3 / 4 * sa ^ 2 * κ * k ^ 2 * D * X - 1 / 2 * ca * κ ^ 2 * k ^ 2 * D * X
      - 1 / 2 * sa ^ 2 * k ^ 2 * D ^ 2 * X + c ^ 2 * ca * κ ^ 2 * X ^ 2
      - 1 / 4 * sa ^ 2 * ca * k ^ 2 * X ^ 2 - 1 / 4 * ca * κ ^ 2 * k ^ 2 * X ^ 2
      - c ^ 2 * κ ^ 2 * D * X ^ 2 + 1 / 4 * sa ^ 2 * k ^ 2 * D * X ^ 2
      + 1 / 4 * κ ^ 2 * k ^ 2 * D * X ^ 2 + ca * κ ^ 2 * D ^ 2 * X ^ 2 - s ^ 2 * d ^ 2 * κ ^ 2
      + 2 * s ^ 2 * c ^ 2 * k ^ 2 + 3 / 4 * d ^ 2 * sa ^ 2 * k ^ 2 + 3 / 2 * s ^ 2 * ca * κ * k ^ 2
      + s ^ 2 * κ ^ 2 * k ^ 2 - 1 / 2 * d ^ 2 * ca * κ ^ 2 * D - 1 / 2 * d ^ 2 * κ ^ 3 * D
      - 3 * s ^ 2 * ca * k ^ 2 * D + 5 / 4 * sa ^ 2 * ca * k ^ 2 * D - s ^ 2 * κ * k ^ 2 * D
      + 3 / 4 * sa ^ 2 * κ * k ^ 2 * D + 1 / 2 * ca ^ 2 * κ * k ^ 2 * D
      + 1 / 2 * sa ^ 2 * k ^ 2 * D ^ 2 - c ^ 2 * ca * κ ^ 2 * X - 1 / 2 * sa ^ 2 * ca * k ^ 2 * X
      + 2 * d ^ 2 * κ * k ^ 2 * X + 1 / 4 * sa ^ 2 * κ * k ^ 2 * X + ca ^ 2 * κ * k ^ 2 * X
      + 1 / 2 * ca * κ ^ 2 * k ^ 2 * X - 1 / 2 * d ^ 2 * κ ^ 2 * D * X - 2 * ca ^ 2 * κ ^ 2 * D * X
      + 2 * c ^ 2 * k ^ 2 * D * X + 3 / 4 * sa ^ 2 * k ^ 2 * D * X + 1 / 2 * ca ^ 2 * k ^ 2 * D * X
      - 5 / 2 * ca * κ * k ^ 2 * D * X - 1 / 4 * sa ^ 2 * k ^ 2 * X ^ 2
      - 1 / 4 * κ ^ 2 * k ^ 2 * X ^ 2 - 5 / 4 * ca * κ ^ 2 * D * X ^ 2 + κ ^ 2 * D ^ 2 * X ^ 2
      + 3 / 4 * d ^ 2 * ca * κ ^ 2 + 3 / 2 * s ^ 2 * ca * k ^ 2 - sa ^ 2 * ca * k ^ 2
      + 1 / 4 * sa ^ 2 * κ * k ^ 2 - 1 / 2 * ca ^ 2 * κ * k ^ 2 + c ^ 2 * κ ^ 2 * D
      - s ^ 2 * k ^ 2 * D - sa ^ 2 * k ^ 2 * D + ca ^ 2 * k ^ 2 * D - ca * κ ^ 2 * D ^ 2
      - c ^ 2 * κ ^ 2 * X - 3 / 4 * d ^ 2 * κ ^ 2 * X - 1 / 2 * κ ^ 4 * X + 2 * d ^ 2 * k ^ 2 * X
      - 1 / 2 * sa ^ 2 * k ^ 2 * X + 3 / 2 * ca ^ 2 * k ^ 2 * X + 1 / 2 * ca * κ * k ^ 2 * X
      + 3 / 2 * ca * κ ^ 2 * D * X + 1 / 4 * κ ^ 3 * D * X - 3 / 2 * ca * k ^ 2 * D * X
      - 1 / 2 * κ * k ^ 2 * D * X - 3 / 2 * κ ^ 2 * D ^ 2 * X + 1 / 4 * ca * κ ^ 2 * X ^ 2
      - 1 / 4 * κ ^ 2 * D * X ^ 2 + 3 / 4 * d ^ 2 * κ ^ 2 - 1 / 4 * sa ^ 2 * k ^ 2 - ca ^ 2 * k ^ 2
      + 5 / 4 * ca * κ ^ 2 * D + 3 / 4 * κ ^ 3 * D + ca * k ^ 2 * D - 1 / 2 * κ * k ^ 2 * D
      + 1 / 2 * κ ^ 2 * D ^ 2 - 1 / 4 * κ ^ 3 * X - 1 / 2 * ca * k ^ 2 * X + 1 / 2 * κ * k ^ 2 * X
      + 7 / 4 * κ ^ 2 * D * X - 2 * k ^ 2 * D * X + 1 / 4 * κ ^ 2 * X ^ 2 - ca * κ ^ 2
      + 1 / 4 * κ ^ 3 - ca * k ^ 2 + 1 / 2 * κ * k ^ 2 - κ ^ 2 * D - 1 / 4 * κ ^ 2) * ha1
      + (-c ^ 2 * d ^ 2 * ca ^ 2 * κ ^ 3 * X - 2 * c ^ 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * X
      - c ^ 2 * d ^ 2 * ca ^ 3 * X ^ 2 - c ^ 2 * d ^ 2 * ca ^ 3 * X
      - 2 * c ^ 2 * d ^ 2 * ca ^ 2 * κ * X + c ^ 2 * d ^ 2 * κ ^ 3 * X + d ^ 2 * ca ^ 2 * κ ^ 3 * X
      + 1 / 2 * d ^ 2 * ca ^ 3 * κ * D * X + 1 / 4 * ca ^ 3 * k ^ 2 * D * X ^ 2
      + 1 / 2 * d ^ 2 * ca ^ 3 * κ * D - 3 * c ^ 2 * d ^ 2 * ca ^ 2 * X
      + 2 * c ^ 2 * d ^ 2 * κ ^ 2 * X + 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * X - d ^ 2 * ca ^ 3 * D * X
      + 1 / 2 * d ^ 2 * ca ^ 2 * κ * D * X + 1 / 2 * ca ^ 3 * k ^ 2 * D * X
      + c ^ 2 * d ^ 2 * ca * X ^ 2 + c ^ 2 * ca ^ 3 * X ^ 2 - 1 / 4 * ca ^ 3 * k ^ 2 * X ^ 2
      - c ^ 2 * ca ^ 2 * D * X ^ 2 + 1 / 4 * ca ^ 2 * k ^ 2 * D * X ^ 2 + ca ^ 3 * D ^ 2 * X ^ 2
      + 1 / 2 * d ^ 2 * ca ^ 3 * D + 1 / 2 * d ^ 2 * ca ^ 2 * κ * D + c ^ 2 * d ^ 2 * ca * X
      + c ^ 2 * ca ^ 3 * X + 2 * c ^ 2 * d ^ 2 * κ * X + c ^ 2 * ca ^ 2 * κ * X
      + 2 * d ^ 2 * ca ^ 2 * κ * X - d ^ 2 * κ ^ 3 * X - 1 / 2 * ca ^ 3 * k ^ 2 * X
      - 2 * c ^ 2 * ca ^ 2 * D * X + 3 / 2 * d ^ 2 * ca ^ 2 * D * X - 2 * c ^ 2 * ca * κ * D * X
      - 1 / 2 * d ^ 2 * ca * κ * D * X + 1 / 2 * ca ^ 2 * k ^ 2 * D * X + 2 * ca ^ 3 * D ^ 2 * X
      - 1 / 4 * ca ^ 2 * k ^ 2 * X ^ 2 - 5 / 4 * ca ^ 3 * D * X ^ 2 - 1 / 4 * ca * k ^ 2 * D * X ^ 2
      + ca ^ 2 * D ^ 2 * X ^ 2 - 3 / 4 * d ^ 2 * ca ^ 3 - c ^ 2 * ca ^ 2 * D
      - 1 / 2 * d ^ 2 * ca * κ * D + ca ^ 3 * D ^ 2 + 3 * c ^ 2 * d ^ 2 * X + 3 * c ^ 2 * ca ^ 2 * X
      + 5 / 4 * d ^ 2 * ca ^ 2 * X - 2 * d ^ 2 * κ ^ 2 * X - 1 / 2 * ca ^ 2 * k ^ 2 * X
      - 2 * c ^ 2 * ca * D * X + d ^ 2 * ca * D * X - ca ^ 3 * D * X - 1 / 2 * d ^ 2 * κ * D * X
      - 3 / 4 * ca ^ 2 * κ * D * X - 1 / 2 * ca * k ^ 2 * D * X + 1 / 2 * ca ^ 2 * D ^ 2 * X
      - c ^ 2 * ca * X ^ 2 + 1 / 4 * ca ^ 3 * X ^ 2 + 1 / 4 * ca * k ^ 2 * X ^ 2 + c ^ 2 * D * X ^ 2
      - 1 / 4 * ca ^ 2 * D * X ^ 2 - 1 / 4 * k ^ 2 * D * X ^ 2 - ca * D ^ 2 * X ^ 2
      - 3 / 4 * d ^ 2 * ca ^ 2 - 1 / 2 * d ^ 2 * ca * D - 5 / 4 * ca ^ 3 * D - 1 / 2 * d ^ 2 * κ * D
      - 5 / 4 * ca ^ 2 * κ * D - 1 / 2 * ca ^ 2 * D ^ 2 - c ^ 2 * ca * X + 1 / 2 * ca ^ 3 * X
      - 2 * d ^ 2 * κ * X - 5 / 4 * ca ^ 2 * κ * X + 1 / 2 * ca * k ^ 2 * X - 3 / 2 * d ^ 2 * D * X
      - 5 / 4 * ca ^ 2 * D * X + 5 / 2 * ca * κ * D * X - 1 / 2 * k ^ 2 * D * X - 2 * ca * D ^ 2 * X
      + 1 / 4 * ca ^ 2 * X ^ 2 + 1 / 4 * k ^ 2 * X ^ 2 + 5 / 4 * ca * D * X ^ 2 - D ^ 2 * X ^ 2
      + 3 / 4 * d ^ 2 * ca + ca ^ 3 + 1 / 4 * ca ^ 2 * κ + c ^ 2 * D - ca * D ^ 2 - c ^ 2 * X
      - 5 / 4 * d ^ 2 * X - ca ^ 2 * X - 1 / 2 * ca * κ * X + 1 / 2 * k ^ 2 * X + 5 / 2 * ca * D * X
      + 5 / 4 * κ * D * X - 1 / 2 * D ^ 2 * X - 1 / 4 * ca * X ^ 2 + 1 / 4 * D * X ^ 2
      + 3 / 4 * d ^ 2 + 5 / 4 * ca ^ 2 + 1 / 4 * ca * D + 5 / 4 * κ * D + 1 / 2 * D ^ 2
      - 1 / 4 * κ * X + 11 / 4 * D * X - 1 / 4 * X ^ 2 - 1 / 4 * κ - D - 1 / 2 * X - 1 / 4) * ha2
      + (c ^ 2 * d ^ 2 * ca * X ^ 2 + c ^ 2 * d ^ 2 * ca * X - 1 / 2 * d ^ 2 * ca * κ * D * X
      - 1 / 4 * ca * k ^ 2 * D * X ^ 2 - 1 / 2 * d ^ 2 * ca * κ * D + c ^ 2 * d ^ 2 * X
      + d ^ 2 * ca * D * X - 1 / 2 * d ^ 2 * κ * D * X - 1 / 2 * ca * k ^ 2 * D * X
      - c ^ 2 * ca * X ^ 2 + 1 / 4 * ca * k ^ 2 * X ^ 2 + c ^ 2 * D * X ^ 2
      - 1 / 4 * k ^ 2 * D * X ^ 2 - ca * D ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca * D
      - 1 / 2 * d ^ 2 * κ * D - c ^ 2 * ca * X + 1 / 2 * ca * k ^ 2 * X + 2 * c ^ 2 * D * X
      - 3 / 2 * d ^ 2 * D * X - 1 / 2 * k ^ 2 * D * X - 2 * ca * D ^ 2 * X + 1 / 4 * k ^ 2 * X ^ 2
      + 5 / 4 * ca * D * X ^ 2 - D ^ 2 * X ^ 2 + 3 / 4 * d ^ 2 * ca + c ^ 2 * D - ca * D ^ 2
      - c ^ 2 * X + 3 / 4 * d ^ 2 * X + 1 / 2 * k ^ 2 * X + ca * D * X + 3 / 4 * κ * D * X
      - 1 / 2 * D ^ 2 * X - 1 / 4 * ca * X ^ 2 + 1 / 4 * D * X ^ 2 + 3 / 4 * d ^ 2 + 5 / 4 * ca * D
      + 3 / 4 * κ * D + 1 / 2 * D ^ 2 - 1 / 2 * ca * X + 1 / 4 * κ * X + 3 / 4 * D * X
      - 1 / 4 * X ^ 2 - ca + 1 / 4 * κ - D - 1 / 2 * X - 1 / 4) * E1
      + (-1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * X - c ^ 2 * d ^ 2 * ca * X ^ 2 + c ^ 2 * d ^ 2 * ca * X
      + 2 * d ^ 2 * ca ^ 2 * D * X + 1 / 2 * d ^ 2 * ca * κ * D * X - 1 / 2 * ca ^ 2 * k ^ 2 * D * X
      + 1 / 4 * ca * k ^ 2 * D * X ^ 2 - 1 / 2 * d ^ 2 * ca * κ * D + c ^ 2 * d ^ 2 * X
      + 1 / 2 * d ^ 2 * κ ^ 2 * X + 1 / 2 * ca ^ 2 * κ ^ 2 * X + 1 / 2 * ca ^ 2 * k ^ 2 * X
      - d ^ 2 * ca * D * X - 1 / 2 * d ^ 2 * κ * D * X - 1 / 2 * ca * k ^ 2 * D * X
      + c ^ 2 * ca * X ^ 2 - 1 / 4 * ca * k ^ 2 * X ^ 2 - c ^ 2 * D * X ^ 2
      + 1 / 4 * k ^ 2 * D * X ^ 2 + ca * D ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca * D
      - 1 / 2 * d ^ 2 * κ * D - c ^ 2 * ca * X + 1 / 2 * ca * k ^ 2 * X - 1 / 2 * d ^ 2 * D * X
      - 2 * ca ^ 2 * D * X - 1 / 4 * k ^ 2 * X ^ 2 - 5 / 4 * ca * D * X ^ 2 + D ^ 2 * X ^ 2
      + 3 / 4 * d ^ 2 * ca + c ^ 2 * D - ca * D ^ 2 - c ^ 2 * X - 3 / 4 * d ^ 2 * X
      - 1 / 2 * κ ^ 2 * X + 3 / 2 * ca * D * X + 1 / 4 * κ * D * X - 3 / 2 * D ^ 2 * X
      + 1 / 4 * ca * X ^ 2 - 1 / 4 * D * X ^ 2 + 3 / 4 * d ^ 2 + 5 / 4 * ca * D + 3 / 4 * κ * D
      + 1 / 2 * D ^ 2 - 1 / 4 * κ * X + 7 / 4 * D * X + 1 / 4 * X ^ 2 - ca + 1 / 4 * κ - D
      - 1 / 4) * E2 + (d ^ 2 * ca ^ 2 * κ ^ 3 * X + 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * X
      + 2 * d ^ 2 * ca ^ 2 * κ * X - d ^ 2 * κ ^ 3 * X - 1 / 2 * ca ^ 2 * κ ^ 3
      + 2 * d ^ 2 * ca ^ 2 * X - 2 * d ^ 2 * κ ^ 2 * X - 1 / 2 * ca ^ 2 * κ ^ 2 * X - ca ^ 2 * κ ^ 2
      + 2 * ca ^ 2 * κ * D - 2 * d ^ 2 * κ * X - ca ^ 2 * κ * X + 2 * ca ^ 2 * D * X
      + 2 * ca * κ * D * X + 1 / 2 * κ ^ 3 + 4 * ca ^ 2 * D - 3 * ca * κ * D - κ ^ 2 * D
      + 2 * c ^ 2 * X - 2 * d ^ 2 * X - 2 * ca ^ 2 * X + 1 / 2 * κ ^ 2 * X + 2 * ca * D * X
      - κ * D * X + 2 * c ^ 2 + 3 / 2 * ca * κ + κ ^ 2 - 3 * ca * D - κ * D + 3 / 2 * ca
      - D) * hDdef + (c ^ 2 * d ^ 2 * ca ^ 2 * κ ^ 4 + 2 * c ^ 2 * d ^ 2 * ca ^ 2 * κ ^ 3
      + 1 / 2 * d ^ 2 * ca ^ 4 * κ ^ 3 + 2 * c ^ 2 * d ^ 2 * ca ^ 3 * κ * X
      + c ^ 2 * d ^ 2 * ca ^ 2 * κ ^ 2 + d ^ 2 * ca ^ 4 * κ ^ 2 - c ^ 2 * d ^ 2 * κ ^ 4
      - d ^ 2 * ca ^ 2 * κ ^ 4 - 2 * d ^ 2 * ca ^ 4 * κ * D - d ^ 2 * ca ^ 3 * κ ^ 2 * D
      + 1 / 2 * ca ^ 4 * κ * k ^ 2 * D + 2 * c ^ 2 * d ^ 2 * ca ^ 3 * X
      - 1 / 2 * ca ^ 3 * κ * k ^ 2 * D * X - 2 * c ^ 2 * d ^ 2 * κ ^ 3 - 3 * d ^ 2 * ca ^ 2 * κ ^ 3
      - 1 / 2 * ca ^ 4 * κ ^ 3 - 1 / 2 * ca ^ 4 * κ * k ^ 2 - 4 * d ^ 2 * ca ^ 4 * D
      + d ^ 2 * ca ^ 3 * κ * D + d ^ 2 * ca ^ 2 * κ ^ 2 * D + ca ^ 4 * k ^ 2 * D
      + 2 * c ^ 2 * d ^ 2 * ca ^ 2 * X - 2 * c ^ 2 * d ^ 2 * ca * κ * X - 2 * c ^ 2 * ca ^ 3 * κ * X
      + 1 / 2 * ca ^ 3 * κ * k ^ 2 * X + 2 * c ^ 2 * ca ^ 2 * κ * D * X
      - 1 / 2 * ca ^ 3 * k ^ 2 * D * X - 1 / 2 * ca ^ 2 * κ * k ^ 2 * D * X
      - 2 * ca ^ 3 * κ * D ^ 2 * X - 2 * c ^ 2 * d ^ 2 * ca ^ 2 - c ^ 2 * d ^ 2 * κ ^ 2
      - c ^ 2 * ca ^ 2 * κ ^ 2 - 3 * d ^ 2 * ca ^ 2 * κ ^ 2 - ca ^ 4 * κ ^ 2 + d ^ 2 * κ ^ 4
      - ca ^ 4 * k ^ 2 + 2 * d ^ 2 * ca ^ 3 * D + 2 * c ^ 2 * ca ^ 2 * κ * D
      + 3 * d ^ 2 * ca ^ 2 * κ * D + 2 * ca ^ 4 * κ * D + 2 * c ^ 2 * ca * κ ^ 2 * D
      + d ^ 2 * ca * κ ^ 2 * D + ca ^ 3 * k ^ 2 * D - ca ^ 2 * κ * k ^ 2 * D
      - 2 * ca ^ 3 * κ * D ^ 2 - 2 * c ^ 2 * ca ^ 3 * X + 1 / 2 * ca ^ 3 * k ^ 2 * X
      + 1 / 2 * ca ^ 2 * κ * k ^ 2 * X + 2 * c ^ 2 * ca ^ 2 * D * X + 5 / 2 * ca ^ 3 * κ * D * X
      - ca ^ 2 * k ^ 2 * D * X + 1 / 2 * ca * κ * k ^ 2 * D * X - 2 * ca ^ 3 * D ^ 2 * X
      - 2 * ca ^ 2 * κ * D ^ 2 * X - 2 * c ^ 2 * ca ^ 2 * κ + 5 / 2 * d ^ 2 * κ ^ 3 + ca ^ 2 * κ ^ 3
      - ca ^ 3 * k ^ 2 + ca ^ 2 * κ * k ^ 2 + 2 * c ^ 2 * ca ^ 2 * D + 5 * d ^ 2 * ca ^ 2 * D
      + 4 * ca ^ 4 * D + 2 * c ^ 2 * ca * κ * D - 3 * d ^ 2 * ca * κ * D - 1 / 2 * ca ^ 3 * κ * D
      - d ^ 2 * κ ^ 2 * D + 1 / 2 * ca ^ 2 * κ ^ 2 * D - ca ^ 2 * k ^ 2 * D - 2 * ca ^ 3 * D ^ 2
      + ca ^ 2 * κ * D ^ 2 - 2 * c ^ 2 * ca ^ 2 * X + 2 * c ^ 2 * ca * κ * X
      - 1 / 2 * ca ^ 3 * κ * X + ca ^ 2 * k ^ 2 * X - 1 / 2 * ca * κ * k ^ 2 * X
      + 2 * c ^ 2 * ca * D * X + 5 / 2 * ca ^ 3 * D * X - 2 * c ^ 2 * κ * D * X
      + 1 / 2 * ca ^ 2 * κ * D * X - 1 / 2 * ca * k ^ 2 * D * X + 1 / 2 * κ * k ^ 2 * D * X
      - 4 * ca ^ 2 * D ^ 2 * X + 2 * ca * κ * D ^ 2 * X + 2 * c ^ 2 * d ^ 2 + c ^ 2 * ca ^ 2
      + 3 / 2 * d ^ 2 * ca ^ 2 - 1 / 2 * ca ^ 3 * κ + 2 * d ^ 2 * κ ^ 2 + 5 / 2 * ca ^ 2 * κ ^ 2
      + ca ^ 2 * k ^ 2 + 2 * c ^ 2 * ca * D - 3 * d ^ 2 * ca * D - 1 / 2 * ca ^ 3 * D
      - d ^ 2 * κ * D - 7 / 2 * ca ^ 2 * κ * D - 5 / 2 * ca * κ ^ 2 * D - ca * k ^ 2 * D
      + 1 / 2 * κ * k ^ 2 * D - 3 * ca ^ 2 * D ^ 2 + 2 * ca * κ * D ^ 2 - 1 / 2 * ca ^ 3 * X
      - 1 / 2 * ca ^ 2 * κ * X + 1 / 2 * ca * k ^ 2 * X - 1 / 2 * κ * k ^ 2 * X + 3 * ca ^ 2 * D * X
      - 5 / 2 * ca * κ * D * X - 2 * ca * D ^ 2 * X + 2 * κ * D ^ 2 * X + 3 / 2 * d ^ 2 * ca
      - 1 / 2 * ca ^ 3 + 3 / 2 * ca ^ 2 * κ + 1 / 2 * ca * κ ^ 2 - 1 / 2 * κ ^ 3 + ca * k ^ 2
      - 1 / 2 * κ * k ^ 2 - 2 * c ^ 2 * D - d ^ 2 * D - 2 * ca ^ 2 * D + 1 / 2 * ca * κ * D
      - κ ^ 2 * D + 3 * ca * D ^ 2 - κ * D ^ 2 - ca ^ 2 * X + 1 / 2 * ca * κ * X
      + 1 / 2 * ca * D * X - 1 / 2 * κ * D * X - 3 / 2 * ca ^ 2 + 1 / 2 * ca * κ - 1 / 2 * ca * D
      - 1 / 2 * κ * D + D ^ 2 - 1 / 2 * ca * X + 1 / 2 * κ * X - ca + 1 / 2 * κ) * hX

/-- DLMF 22.9.10: cyclic identity (three points, rank 2), at points where the
functions are finite. -/
@[dlmf 22.9.E7, dlmf 22.9.E10]
theorem jacobiCyclicD_pairwise_sum_three_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 3 z k) k)
        (hreg4 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 4 m 3 z k) k) :
    jacobiCyclicD 2 1 3 z k * jacobiCyclicD 2 2 3 z k + jacobiCyclicD 2 2 3 z k *
      jacobiCyclicD 2 3 3 z k + jacobiCyclicD 2 3 3 z k * jacobiCyclicD 2 1 3 z k =
        jacobiCyclicKappa k * (jacobiCyclicKappa k + 2) ∧
    jacobiCyclicD 4 1 3 z k * jacobiCyclicD 4 2 3 z k + jacobiCyclicD 4 2 3 z k *
      jacobiCyclicD 4 3 3 z k + jacobiCyclicD 4 3 3 z k * jacobiCyclicD 4 1 3 z k =
        jacobiCyclicKappa k * (jacobiCyclicKappa k + 2) := by
  constructor
  · have V := jacobiCyclicArg_two_three_values hk z hreg2
    have W := jacobiSnCnDnk_two_mul_completeEllipticK_div_three hk
    simp only at V W
    obtain ⟨hn, hD, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := V
    obtain ⟨hna, -, hsa, -, -, -, -, E1, E2⟩ := W
    obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
    obtain ⟨ha1, ha2⟩ := jacobi_sq_sum hk hna
    have hκ := jacobiDn_two_mul_completeEllipticK_div_three_ne_zero hk
    have hk0 : k ≠ 0 := ne_zero_of_mem_jacobiModulusDomain hk
    simp only [jacobiCyclicKappa, e3, e6, e9]
    generalize jacobiSn z k = s at *
    generalize jacobiCn z k = c at *
    generalize jacobiDn z k = d at *
    generalize jacobiSn (2 * completeEllipticK k / 3) k = sa at *
    generalize jacobiCn (2 * completeEllipticK k / 3) k = ca at *
    generalize jacobiDn (2 * completeEllipticK k / 3) k = κ at *
    generalize hDdef : 1 - k ^ 2 * s ^ 2 * sa ^ 2 = D at hD ⊢
    have hE : 1 - κ ^ 2 ≠ 0 := by
      intro h; apply hsa; have : k ^ 2 * sa ^ 2 = 0 := by linear_combination ha2 + h
      simpa [hk0] using this
    have hF : 1 + κ ≠ 0 := by
      intro h; apply hE; have : κ = -1 := by linear_combination h
      rw [this]; ring
    have hX := mul_inv_cancel₀ hκ
    generalize κ⁻¹ = X at hX
    field_simp
    linear_combination (-d ^ 2 * ca ^ 4 * k ^ 2 + d ^ 2 * ca ^ 2 * k ^ 2 + ca ^ 4 * k ^ 2
        - ca ^ 2 * k ^ 2) * h1 + (d ^ 2 * ca ^ 5 * κ + c ^ 2 * ca ^ 4 * k ^ 2
        + 1 / 2 * ca ^ 5 * κ ^ 2 * D + 1 / 2 * ca ^ 5 * κ * D * X + d ^ 2 * ca ^ 5
        - d ^ 2 * ca ^ 4 * κ + ca ^ 5 * κ * D - d ^ 2 * ca ^ 3 * κ - 2 * ca ^ 5 * κ
        - c ^ 2 * ca ^ 2 * k ^ 2 + 1 / 2 * ca ^ 4 * κ * D - 1 / 2 * ca ^ 3 * κ ^ 2 * D - ca ^ 5 * X
        - 1 / 2 * ca ^ 3 * κ * D * X - d ^ 2 * ca ^ 3 - 3 * ca ^ 5 + d ^ 2 * ca ^ 2 * κ
        + 2 * ca ^ 4 * κ + 1 / 2 * ca ^ 4 * D - 3 / 2 * ca ^ 3 * κ * D - 3 / 2 * ca ^ 2 * κ ^ 2 * D
        - 3 / 2 * ca ^ 2 * κ * D * X + ca ^ 4 + 3 * ca ^ 3 * κ - ca ^ 2 * κ ^ 2 - 1 / 2 * ca ^ 3 * D
        - 2 * ca ^ 2 * κ * D + ca ^ 3 * X - ca ^ 2 * κ * X + 4 * ca ^ 3 - 3 * ca ^ 2 * κ
        + ca ^ 2 * D + 1 / 2 * ca * κ * D + 3 / 2 * κ ^ 2 * D + 3 / 2 * κ * D * X - ca * κ + κ ^ 2
        + 1 / 2 * ca * D + 3 / 2 * κ * D + κ * X - ca + κ - 3 / 2 * D - 1) * h2
        + (1 / 2 * d ^ 4 * sa ^ 2 * ca ^ 3 * k ^ 2 * X + 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 3 * k ^ 4 * X
        + 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 2 * k ^ 4 * X ^ 2
        - 1 / 2 * d ^ 4 * sa ^ 2 * ca ^ 2 * k ^ 2 * X + 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 2 * k ^ 4 * X
        - s ^ 2 * d ^ 2 * ca ^ 3 * κ * k ^ 2 - s ^ 2 * c ^ 2 * ca ^ 2 * k ^ 4
        - 1 / 2 * s ^ 2 * ca ^ 3 * κ ^ 2 * k ^ 2 * D - 1 / 2 * d ^ 4 * ca ^ 3 * κ ^ 2 * X
        - d ^ 2 * sa ^ 2 * ca ^ 3 * k ^ 2 * X + 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * X
        + 1 / 2 * d ^ 2 * ca ^ 3 * κ ^ 2 * k ^ 2 * X - 1 / 2 * sa ^ 2 * ca ^ 3 * k ^ 4 * X
        - 1 / 2 * d ^ 2 * ca ^ 3 * κ ^ 3 * D * X + 1 / 4 * d ^ 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * D * X
        - 1 / 2 * s ^ 2 * ca ^ 3 * κ * k ^ 2 * D * X
        + 1 / 4 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * D ^ 2 * X
        - 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X ^ 2 - 1 / 2 * sa ^ 2 * ca ^ 2 * k ^ 4 * X ^ 2
        - s ^ 2 * d ^ 2 * ca ^ 3 * k ^ 2 + s ^ 2 * d ^ 2 * ca ^ 2 * κ * k ^ 2
        + 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 - s ^ 2 * ca ^ 3 * κ * k ^ 2 * D
        + 1 / 4 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * D ^ 2 + 1 / 2 * d ^ 4 * ca ^ 2 * κ ^ 2 * X
        + d ^ 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * X + 1 / 2 * d ^ 2 * sa ^ 2 * ca * κ * k ^ 2 * X
        + 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X - 1 / 2 * sa ^ 2 * ca ^ 2 * k ^ 4 * X
        - 3 / 4 * d ^ 2 * sa ^ 2 * ca * k ^ 2 * D * X - 1 / 4 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * D * X
        + 1 / 4 * sa ^ 2 * ca ^ 2 * k ^ 2 * D ^ 2 * X + 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * D ^ 2 * X
        - 1 / 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * D * X ^ 2 + s ^ 2 * d ^ 2 * ca ^ 2 * k ^ 2
        - 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 2 * k ^ 2 + 1 / 2 * d ^ 2 * sa ^ 2 * ca * κ * k ^ 2
        + 2 * s ^ 2 * ca ^ 3 * κ * k ^ 2 - 1 / 2 * d ^ 2 * sa ^ 2 * ca * k ^ 2 * D
        - 1 / 2 * s ^ 2 * ca ^ 2 * κ * k ^ 2 * D - 1 / 4 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * D
        + 1 / 4 * sa ^ 2 * ca ^ 2 * k ^ 2 * D ^ 2 + 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * D ^ 2
        + 2 * d ^ 2 * ca ^ 3 * κ ^ 2 * X - 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 3 * X
        + s ^ 2 * ca ^ 3 * k ^ 2 * X - d ^ 2 * ca ^ 3 * k ^ 2 * X
        + 1 / 2 * sa ^ 2 * ca ^ 3 * k ^ 2 * X + 1 / 2 * d ^ 2 * sa ^ 2 * κ * k ^ 2 * X
        - 1 / 2 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * X - 1 / 2 * ca ^ 3 * κ ^ 2 * k ^ 2 * X
        - 1 / 4 * d ^ 2 * ca ^ 2 * κ ^ 2 * D * X + 1 / 2 * ca ^ 3 * κ ^ 3 * D * X
        + 1 / 4 * d ^ 2 * sa ^ 2 * k ^ 2 * D * X - 3 / 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * D * X
        - 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * D * X - 1 / 4 * ca ^ 2 * κ ^ 3 * D ^ 2 * X
        + 1 / 4 * sa ^ 2 * ca * k ^ 2 * D ^ 2 * X + 1 / 4 * sa ^ 2 * κ * k ^ 2 * D ^ 2 * X
        + 1 / 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * X ^ 2 + 1 / 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X ^ 2
        + 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 3 - 1 / 2 * d ^ 2 * sa ^ 2 * ca * k ^ 2
        + 3 * s ^ 2 * ca ^ 3 * k ^ 2 - d ^ 2 * ca ^ 3 * k ^ 2 + 1 / 2 * d ^ 2 * sa ^ 2 * κ * k ^ 2
        - 2 * s ^ 2 * ca ^ 2 * κ * k ^ 2 - 1 / 2 * sa ^ 2 * ca ^ 2 * κ * k ^ 2
        - 1 / 2 * d ^ 2 * sa ^ 2 * k ^ 2 * D - 1 / 2 * s ^ 2 * ca ^ 2 * k ^ 2 * D
        - 3 / 4 * sa ^ 2 * ca ^ 2 * k ^ 2 * D + 1 / 2 * s ^ 2 * ca * κ * k ^ 2 * D
        - 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * D + 3 / 2 * s ^ 2 * κ ^ 2 * k ^ 2 * D
        + 1 / 4 * ca ^ 2 * κ ^ 3 * D ^ 2 + 1 / 4 * sa ^ 2 * ca * k ^ 2 * D ^ 2
        + 1 / 4 * sa ^ 2 * κ * k ^ 2 * D ^ 2 - d ^ 2 * ca ^ 2 * κ ^ 2 * X
        - 1 / 2 * d ^ 2 * ca * κ ^ 3 * X - 1 / 2 * d ^ 2 * sa ^ 2 * k ^ 2 * X
        + 1 / 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * X - 1 / 2 * sa ^ 2 * ca * κ * k ^ 2 * X
        - 1 / 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X + 3 / 4 * d ^ 2 * ca * κ ^ 2 * D * X
        + 3 / 2 * d ^ 2 * κ ^ 3 * D * X + 1 / 4 * ca ^ 2 * κ ^ 3 * D * X
        + 1 / 2 * sa ^ 2 * ca * k ^ 2 * D * X + 3 / 2 * s ^ 2 * κ * k ^ 2 * D * X
        - 1 / 4 * sa ^ 2 * κ * k ^ 2 * D * X - 1 / 4 * ca ^ 2 * κ ^ 2 * D ^ 2 * X
        - 1 / 4 * ca * κ ^ 3 * D ^ 2 * X - 1 / 4 * sa ^ 2 * k ^ 2 * D ^ 2 * X
        + 1 / 2 * ca ^ 2 * κ ^ 2 * D * X ^ 2 - 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 2
        + 1 / 2 * d ^ 2 * ca * κ ^ 3 - d ^ 2 * sa ^ 2 * k ^ 2 - 2 * s ^ 2 * ca ^ 2 * k ^ 2
        + sa ^ 2 * ca ^ 2 * k ^ 2 - s ^ 2 * ca * κ * k ^ 2 - 1 / 2 * sa ^ 2 * ca * κ * k ^ 2
        + s ^ 2 * κ ^ 2 * k ^ 2 - 1 / 2 * d ^ 2 * ca * κ ^ 2 * D - 1 / 4 * ca ^ 2 * κ ^ 3 * D
        + 1 / 2 * s ^ 2 * ca * k ^ 2 * D + 1 / 4 * sa ^ 2 * ca * k ^ 2 * D
        + 3 / 2 * s ^ 2 * κ * k ^ 2 * D - 1 / 4 * sa ^ 2 * κ * k ^ 2 * D
        + 1 / 4 * ca ^ 2 * κ ^ 2 * D ^ 2 + 1 / 4 * ca * κ ^ 3 * D ^ 2
        - 1 / 4 * sa ^ 2 * k ^ 2 * D ^ 2 - 3 / 2 * ca ^ 3 * κ ^ 2 * X + 1 / 2 * d ^ 2 * κ ^ 3 * X
        + 1 / 2 * ca ^ 2 * κ ^ 3 * X + ca ^ 3 * k ^ 2 * X + s ^ 2 * κ * k ^ 2 * X
        - 1 / 2 * sa ^ 2 * κ * k ^ 2 * X - ca ^ 2 * κ * k ^ 2 * X - 1 / 4 * d ^ 2 * κ ^ 2 * D * X
        + 1 / 2 * ca ^ 2 * κ ^ 2 * D * X + 1 / 4 * ca * κ ^ 3 * D * X
        + 1 / 2 * sa ^ 2 * k ^ 2 * D * X - 1 / 4 * ca * κ ^ 2 * D ^ 2 * X
        - 1 / 4 * κ ^ 3 * D ^ 2 * X - 1 / 2 * ca ^ 2 * κ ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca * κ ^ 2
        + 1 / 2 * d ^ 2 * κ ^ 3 - 1 / 2 * ca ^ 2 * κ ^ 3 - s ^ 2 * ca * k ^ 2
        + 1 / 2 * sa ^ 2 * ca * k ^ 2 + ca ^ 3 * k ^ 2 + s ^ 2 * κ * k ^ 2
        - 1 / 2 * sa ^ 2 * κ * k ^ 2 - 1 / 2 * d ^ 2 * κ ^ 2 * D - 3 / 4 * ca ^ 2 * κ ^ 2 * D
        - 1 / 4 * ca * κ ^ 3 * D - 3 / 2 * s ^ 2 * k ^ 2 * D + 5 / 4 * sa ^ 2 * k ^ 2 * D
        + 1 / 4 * ca * κ ^ 2 * D ^ 2 + 1 / 4 * κ ^ 3 * D ^ 2 + 1 / 2 * d ^ 2 * κ ^ 2 * X
        + 1 / 2 * ca ^ 2 * κ ^ 2 * X + 1 / 2 * ca * κ ^ 3 * X - 1 / 2 * ca * κ ^ 2 * D * X
        - 5 / 4 * κ ^ 3 * D * X + 1 / 4 * κ ^ 2 * D ^ 2 * X - d ^ 2 * κ ^ 2 + ca ^ 2 * κ ^ 2
        - 1 / 2 * ca * κ ^ 3 - s ^ 2 * k ^ 2 + 1 / 2 * sa ^ 2 * k ^ 2 + ca ^ 2 * k ^ 2
        + 1 / 4 * ca * κ ^ 2 * D - 1 / 4 * κ ^ 3 * D - 1 / 4 * κ ^ 2 * D ^ 2 - 1 / 2 * κ ^ 3 * X
        - 1 / 2 * κ ^ 2 * D * X + 1 / 2 * ca * κ ^ 2 - 1 / 2 * κ ^ 3 + 5 / 4 * κ ^ 2 * D
        + 1 / 2 * κ ^ 2) * ha1 + (-1 / 2 * d ^ 4 * ca ^ 5 * X - 1 / 2 * d ^ 2 * ca ^ 5 * k ^ 2 * X
        - 1 / 2 * d ^ 2 * ca ^ 4 * k ^ 2 * X ^ 2 + 1 / 2 * d ^ 4 * ca ^ 4 * X
        - 1 / 2 * d ^ 2 * ca ^ 4 * k ^ 2 * X + 1 / 2 * d ^ 4 * ca ^ 3 * X + d ^ 2 * ca ^ 5 * X
        - 1 / 2 * d ^ 2 * ca ^ 4 * κ * X + 1 / 2 * d ^ 2 * ca ^ 3 * k ^ 2 * X
        + 1 / 2 * ca ^ 5 * k ^ 2 * X - 1 / 4 * d ^ 2 * ca ^ 4 * D * X
        - 1 / 4 * ca ^ 4 * κ * D ^ 2 * X + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X ^ 2
        + 1 / 2 * ca ^ 4 * k ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca ^ 4 * κ - 1 / 4 * ca ^ 4 * κ * D ^ 2
        - 1 / 2 * d ^ 4 * ca ^ 2 * X - d ^ 2 * ca ^ 4 * X - 1 / 2 * d ^ 2 * ca ^ 3 * κ * X
        + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X + 1 / 2 * ca ^ 4 * k ^ 2 * X
        + 3 / 4 * d ^ 2 * ca ^ 3 * D * X + 1 / 4 * ca ^ 4 * κ * D * X - 1 / 4 * ca ^ 4 * D ^ 2 * X
        - 1 / 4 * ca ^ 3 * κ * D ^ 2 * X + 1 / 2 * ca ^ 4 * D * X ^ 2 + 1 / 2 * d ^ 2 * ca ^ 4
        - 1 / 2 * d ^ 2 * ca ^ 3 * κ + 1 / 2 * d ^ 2 * ca ^ 3 * D + 1 / 4 * ca ^ 4 * κ * D
        - 1 / 4 * ca ^ 4 * D ^ 2 - 1 / 4 * ca ^ 3 * κ * D ^ 2 - 1 / 2 * ca ^ 5 * X
        + 1 / 2 * ca ^ 4 * κ * X - 1 / 2 * ca ^ 3 * k ^ 2 * X + 3 / 2 * ca ^ 4 * D * X
        + 1 / 4 * ca ^ 3 * κ * D * X - 1 / 4 * ca ^ 3 * D ^ 2 * X - 1 / 2 * ca ^ 4 * X ^ 2
        - 1 / 2 * ca ^ 2 * k ^ 2 * X ^ 2 + 3 / 2 * d ^ 2 * ca ^ 3 + 1 / 2 * ca ^ 4 * κ
        + 1 / 2 * d ^ 2 * ca ^ 2 * D + 3 / 4 * ca ^ 4 * D + 1 / 4 * ca ^ 3 * κ * D
        - 1 / 4 * ca ^ 3 * D ^ 2 + 3 / 2 * d ^ 2 * ca ^ 2 * X - 1 / 2 * ca ^ 4 * X
        + 1 / 2 * d ^ 2 * ca * κ * X + 1 / 2 * ca ^ 3 * κ * X - 1 / 2 * ca ^ 2 * k ^ 2 * X
        - 3 / 4 * d ^ 2 * ca * D * X - 1 / 2 * ca ^ 3 * D * X + 1 / 2 * ca ^ 2 * D ^ 2 * X
        + 1 / 4 * ca * κ * D ^ 2 * X - 1 / 2 * ca ^ 2 * D * X ^ 2 + 1 / 2 * d ^ 2 * ca ^ 2 - ca ^ 4
        + 1 / 2 * d ^ 2 * ca * κ + 1 / 2 * ca ^ 3 * κ - 1 / 2 * d ^ 2 * ca * D - 1 / 4 * ca ^ 3 * D
        + 1 / 2 * ca ^ 2 * D ^ 2 + 1 / 4 * ca * κ * D ^ 2 - 1 / 2 * ca ^ 3 * X
        + 1 / 2 * d ^ 2 * κ * X + ca ^ 2 * κ * X + 1 / 4 * d ^ 2 * D * X - 2 * ca ^ 2 * D * X
        - 1 / 4 * ca * κ * D * X + 1 / 4 * ca * D ^ 2 * X + 1 / 4 * κ * D ^ 2 * X
        + 1 / 2 * ca ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca - 3 / 2 * ca ^ 3 + 1 / 2 * d ^ 2 * κ
        - 1 / 2 * d ^ 2 * D - 2 * ca ^ 2 * D - 1 / 4 * ca * κ * D + 1 / 4 * ca * D ^ 2
        + 1 / 4 * κ * D ^ 2 - 1 / 2 * d ^ 2 * X + 1 / 2 * ca ^ 2 * X - 1 / 2 * ca * κ * X
        + 1 / 2 * ca * D * X - 1 / 4 * κ * D * X - 1 / 4 * D ^ 2 * X - d ^ 2 - 1 / 2 * ca ^ 2
        - 1 / 2 * ca * κ + 1 / 4 * ca * D - 1 / 4 * κ * D - 1 / 4 * D ^ 2 - 1 / 2 * κ * X
        + 1 / 2 * D * X + 1 / 2 * ca - 1 / 2 * κ + 5 / 4 * D + 1 / 2) * ha2
        + (1 / 2 * d ^ 4 * ca ^ 3 * X + 1 / 2 * d ^ 2 * ca ^ 3 * k ^ 2 * X
        + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X ^ 2 - 1 / 2 * d ^ 4 * ca ^ 2 * X
        + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X - d ^ 2 * ca ^ 3 * X + 1 / 2 * d ^ 2 * ca ^ 2 * κ * X
        - 1 / 2 * ca ^ 3 * k ^ 2 * X + 1 / 4 * d ^ 2 * ca ^ 2 * D * X
        + 1 / 4 * ca ^ 2 * κ * D ^ 2 * X - 1 / 2 * ca ^ 2 * k ^ 2 * X ^ 2
        + 1 / 2 * d ^ 2 * ca ^ 2 * κ + 1 / 4 * ca ^ 2 * κ * D ^ 2 + d ^ 2 * ca ^ 2 * X
        + 1 / 2 * d ^ 2 * ca * κ * X - 1 / 2 * ca ^ 2 * k ^ 2 * X - 3 / 4 * d ^ 2 * ca * D * X
        - 1 / 4 * ca ^ 2 * κ * D * X + 1 / 4 * ca ^ 2 * D ^ 2 * X + 1 / 4 * ca * κ * D ^ 2 * X
        - 1 / 2 * ca ^ 2 * D * X ^ 2 - 1 / 2 * d ^ 2 * ca ^ 2 + 1 / 2 * d ^ 2 * ca * κ
        - 1 / 2 * d ^ 2 * ca * D - 1 / 4 * ca ^ 2 * κ * D + 1 / 4 * ca ^ 2 * D ^ 2
        + 1 / 4 * ca * κ * D ^ 2 + 1 / 2 * ca ^ 3 * X + 1 / 2 * d ^ 2 * κ * X
        - 1 / 2 * ca ^ 2 * κ * X + 1 / 4 * d ^ 2 * D * X - 3 / 2 * ca ^ 2 * D * X
        - 1 / 4 * ca * κ * D * X + 1 / 4 * ca * D ^ 2 * X + 1 / 4 * κ * D ^ 2 * X
        + 1 / 2 * ca ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca + 1 / 2 * d ^ 2 * κ - 1 / 2 * ca ^ 2 * κ
        - 1 / 2 * d ^ 2 * D - 3 / 4 * ca ^ 2 * D - 1 / 4 * ca * κ * D + 1 / 4 * ca * D ^ 2
        + 1 / 4 * κ * D ^ 2 - 1 / 2 * d ^ 2 * X + 1 / 2 * ca ^ 2 * X - 1 / 2 * ca * κ * X
        + 1 / 2 * ca * D * X - 1 / 4 * κ * D * X - 1 / 4 * D ^ 2 * X - d ^ 2 + ca ^ 2
        - 1 / 2 * ca * κ + 1 / 4 * ca * D - 1 / 4 * κ * D - 1 / 4 * D ^ 2 - 1 / 2 * κ * X
        + 1 / 2 * D * X + 1 / 2 * ca - 1 / 2 * κ + 5 / 4 * D + 1 / 2) * E1
        + (-1 / 2 * d ^ 4 * ca ^ 3 * X + 1 / 2 * d ^ 2 * ca ^ 3 * k ^ 2 * X
        - 1 / 2 * d ^ 2 * ca ^ 3 * κ * D * X - 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X ^ 2
        + 1 / 2 * d ^ 4 * ca ^ 2 * X + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X + 2 * d ^ 2 * ca ^ 3 * X
        - 1 / 2 * d ^ 2 * ca ^ 2 * κ * X - 1 / 2 * ca ^ 3 * k ^ 2 * X
        - 1 / 4 * d ^ 2 * ca ^ 2 * D * X + 1 / 2 * ca ^ 3 * κ * D * X
        - 1 / 4 * ca ^ 2 * κ * D ^ 2 * X + 1 / 2 * ca ^ 2 * k ^ 2 * X ^ 2
        + 1 / 2 * d ^ 2 * ca ^ 2 * κ + 1 / 4 * ca ^ 2 * κ * D ^ 2 - d ^ 2 * ca ^ 2 * X
        - 1 / 2 * d ^ 2 * ca * κ * X - 1 / 2 * ca ^ 2 * k ^ 2 * X + 3 / 4 * d ^ 2 * ca * D * X
        + 3 / 2 * d ^ 2 * κ * D * X + 1 / 4 * ca ^ 2 * κ * D * X - 1 / 4 * ca ^ 2 * D ^ 2 * X
        - 1 / 4 * ca * κ * D ^ 2 * X + 1 / 2 * ca ^ 2 * D * X ^ 2 - 1 / 2 * d ^ 2 * ca ^ 2
        + 1 / 2 * d ^ 2 * ca * κ - 1 / 2 * d ^ 2 * ca * D - 1 / 4 * ca ^ 2 * κ * D
        + 1 / 4 * ca ^ 2 * D ^ 2 + 1 / 4 * ca * κ * D ^ 2 - 3 / 2 * ca ^ 3 * X
        + 1 / 2 * d ^ 2 * κ * X + 1 / 2 * ca ^ 2 * κ * X - 1 / 4 * d ^ 2 * D * X
        + 1 / 2 * ca ^ 2 * D * X + 1 / 4 * ca * κ * D * X - 1 / 4 * ca * D ^ 2 * X
        - 1 / 4 * κ * D ^ 2 * X - 1 / 2 * ca ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca + 1 / 2 * d ^ 2 * κ
        - 1 / 2 * ca ^ 2 * κ - 1 / 2 * d ^ 2 * D - 3 / 4 * ca ^ 2 * D - 1 / 4 * ca * κ * D
        + 1 / 4 * ca * D ^ 2 + 1 / 4 * κ * D ^ 2 + 1 / 2 * d ^ 2 * X + 1 / 2 * ca ^ 2 * X
        + 1 / 2 * ca * κ * X - 1 / 2 * ca * D * X - 5 / 4 * κ * D * X + 1 / 4 * D ^ 2 * X - d ^ 2
        + ca ^ 2 - 1 / 2 * ca * κ + 1 / 4 * ca * D - 1 / 4 * κ * D - 1 / 4 * D ^ 2 - 1 / 2 * κ * X
        - 1 / 2 * D * X + 1 / 2 * ca - 1 / 2 * κ + 5 / 4 * D + 1 / 2) * E2 + (-d ^ 2 * ca ^ 3 * κ
        - 1 / 2 * ca ^ 3 * κ ^ 2 * D - 1 / 2 * ca ^ 3 * κ * D * X - d ^ 2 * ca ^ 3
        + d ^ 2 * ca ^ 2 * κ - ca ^ 3 * κ * D + d ^ 2 * ca ^ 2 + 2 * ca ^ 3 * κ
        - 1 / 2 * ca ^ 2 * κ * D + ca ^ 3 * X + 3 * ca ^ 3 - 2 * ca ^ 2 * κ - 1 / 2 * ca ^ 2 * D
        + 1 / 2 * ca * κ * D + 3 / 2 * κ ^ 2 * D + 3 / 2 * κ * D * X - 2 * ca ^ 2 - ca * κ + κ ^ 2
        + 1 / 2 * ca * D + 3 / 2 * κ * D + κ * X - ca + κ - 3 / 2 * D - 1) * hDdef
        + (d ^ 4 * ca ^ 5 * κ + 1 / 2 * d ^ 2 * ca ^ 5 * κ ^ 2 * D + d ^ 2 * ca ^ 4 * κ * k ^ 2 * X
        + d ^ 4 * ca ^ 5 - d ^ 4 * ca ^ 4 * κ - d ^ 2 * ca ^ 5 * k ^ 2 + d ^ 2 * ca ^ 5 * κ * D
        + d ^ 2 * ca ^ 4 * k ^ 2 * X - d ^ 4 * ca ^ 3 * κ - 3 * d ^ 2 * ca ^ 5 * κ
        + d ^ 2 * ca ^ 4 * κ ^ 2 + d ^ 2 * ca ^ 4 * k ^ 2 + 1 / 2 * d ^ 2 * ca ^ 4 * κ * D
        - 1 / 2 * d ^ 2 * ca ^ 3 * κ ^ 2 * D - 1 / 2 * ca ^ 5 * κ ^ 2 * D
        + 1 / 2 * ca ^ 4 * κ ^ 2 * D ^ 2 + d ^ 2 * ca ^ 3 * k ^ 2 * X
        - d ^ 2 * ca ^ 2 * κ * k ^ 2 * X - ca ^ 4 * κ * k ^ 2 * X - d ^ 4 * ca ^ 3
        - 4 * d ^ 2 * ca ^ 5 + d ^ 4 * ca ^ 2 * κ + 3 * d ^ 2 * ca ^ 4 * κ + d ^ 2 * ca ^ 3 * κ ^ 2
        + d ^ 2 * ca ^ 3 * k ^ 2 + ca ^ 5 * k ^ 2 + 1 / 2 * d ^ 2 * ca ^ 4 * D
        - 3 / 2 * d ^ 2 * ca ^ 3 * κ * D - ca ^ 5 * κ * D - 3 / 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * D
        - 1 / 2 * ca ^ 4 * κ ^ 2 * D + ca ^ 4 * κ * D ^ 2 + 1 / 2 * ca ^ 3 * κ ^ 2 * D ^ 2
        - ca ^ 4 * k ^ 2 * X - ca ^ 4 * κ * D * X + 4 * d ^ 2 * ca ^ 3 * κ + 2 * ca ^ 5 * κ
        - d ^ 2 * ca ^ 2 * κ ^ 2 - ca ^ 4 * κ ^ 2 - d ^ 2 * ca ^ 2 * k ^ 2
        - 1 / 2 * d ^ 2 * ca ^ 3 * D - 3 * d ^ 2 * ca ^ 2 * κ * D - 5 / 2 * ca ^ 4 * κ * D
        + 1 / 2 * ca ^ 4 * D ^ 2 + 3 / 2 * ca ^ 3 * κ * D ^ 2 + ca ^ 4 * κ * X - ca ^ 3 * k ^ 2 * X
        + ca ^ 2 * κ * k ^ 2 * X - ca ^ 4 * D * X + 2 * d ^ 2 * ca ^ 3 + 3 * ca ^ 5
        - 3 * d ^ 2 * ca ^ 2 * κ - ca ^ 4 * κ - d ^ 2 * ca * κ ^ 2 - ca ^ 3 * κ ^ 2 - ca ^ 3 * k ^ 2
        - d ^ 2 * ca ^ 2 * D - 2 * ca ^ 4 * D + 3 / 2 * d ^ 2 * ca * κ * D
        + 3 / 2 * d ^ 2 * κ ^ 2 * D + 3 / 2 * ca ^ 2 * κ ^ 2 * D + 1 / 2 * ca ^ 3 * D ^ 2
        - 1 / 2 * ca * κ ^ 2 * D ^ 2 + ca ^ 4 * X - ca ^ 3 * D * X + ca ^ 2 * κ * D * X
        - d ^ 2 * ca ^ 2 + ca ^ 4 + d ^ 2 * ca * κ - 3 * ca ^ 3 * κ + 1 / 2 * d ^ 2 * ca * D
        - 2 * ca ^ 3 * D - 1 / 2 * d ^ 2 * κ * D + 5 * ca ^ 2 * κ * D + 1 / 2 * ca * κ ^ 2 * D
        - 1 / 2 * κ ^ 2 * D ^ 2 + ca ^ 3 * X - ca ^ 2 * κ * X - d ^ 2 * ca + ca ^ 3 + d ^ 2 * κ
        + ca * κ ^ 2 - 3 / 2 * d ^ 2 * D + 3 * ca ^ 2 * D - 3 / 2 * ca * κ * D - κ ^ 2 * D
        - 1 / 2 * ca * D ^ 2 + 1 / 2 * κ * D ^ 2 - d ^ 2 - ca * κ + ca * D - κ * D + 3 / 2 * D ^ 2
        + D) * hX
  · have V := jacobiCyclicArg_four_three_values hk z hreg4
    have W := jacobiSnCnDnk_two_mul_completeEllipticK_div_three hk
    simp only at V W
    obtain ⟨hn, hD, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := V
    obtain ⟨hna, -, hsa, -, -, -, -, E1, E2⟩ := W
    obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
    obtain ⟨ha1, ha2⟩ := jacobi_sq_sum hk hna
    have hκ := jacobiDn_two_mul_completeEllipticK_div_three_ne_zero hk
    have hk0 : k ≠ 0 := ne_zero_of_mem_jacobiModulusDomain hk
    simp only [jacobiCyclicKappa, e3, e6, e9]
    generalize jacobiSn z k = s at *
    generalize jacobiCn z k = c at *
    generalize jacobiDn z k = d at *
    generalize jacobiSn (2 * completeEllipticK k / 3) k = sa at *
    generalize jacobiCn (2 * completeEllipticK k / 3) k = ca at *
    generalize jacobiDn (2 * completeEllipticK k / 3) k = κ at *
    generalize hDdef : 1 - k ^ 2 * s ^ 2 * sa ^ 2 = D at hD ⊢
    have hE : 1 - κ ^ 2 ≠ 0 := by
      intro h; apply hsa; have : k ^ 2 * sa ^ 2 = 0 := by linear_combination ha2 + h
      simpa [hk0] using this
    have hF : 1 + κ ≠ 0 := by
      intro h; apply hE; have : κ = -1 := by linear_combination h
      rw [this]; ring
    have hX := mul_inv_cancel₀ hκ
    generalize κ⁻¹ = X at hX
    field_simp
    linear_combination (-d ^ 2 * ca ^ 4 * k ^ 2 + d ^ 2 * ca ^ 2 * k ^ 2 + ca ^ 4 * k ^ 2
        - ca ^ 2 * k ^ 2) * h1 + (d ^ 2 * ca ^ 5 * κ + c ^ 2 * ca ^ 4 * k ^ 2
        + 1 / 2 * ca ^ 5 * κ ^ 2 * D + 1 / 2 * ca ^ 5 * κ * D * X + d ^ 2 * ca ^ 5
        - d ^ 2 * ca ^ 4 * κ + ca ^ 5 * κ * D - d ^ 2 * ca ^ 3 * κ - 2 * ca ^ 5 * κ
        - c ^ 2 * ca ^ 2 * k ^ 2 + 1 / 2 * ca ^ 4 * κ * D - 1 / 2 * ca ^ 3 * κ ^ 2 * D - ca ^ 5 * X
        - 1 / 2 * ca ^ 3 * κ * D * X - d ^ 2 * ca ^ 3 - 3 * ca ^ 5 + d ^ 2 * ca ^ 2 * κ
        + 2 * ca ^ 4 * κ + 1 / 2 * ca ^ 4 * D - 3 / 2 * ca ^ 3 * κ * D - 3 / 2 * ca ^ 2 * κ ^ 2 * D
        - 3 / 2 * ca ^ 2 * κ * D * X + ca ^ 4 + 3 * ca ^ 3 * κ - ca ^ 2 * κ ^ 2 - 1 / 2 * ca ^ 3 * D
        - 2 * ca ^ 2 * κ * D + ca ^ 3 * X - ca ^ 2 * κ * X + 4 * ca ^ 3 - 3 * ca ^ 2 * κ
        + ca ^ 2 * D + 1 / 2 * ca * κ * D + 3 / 2 * κ ^ 2 * D + 3 / 2 * κ * D * X - ca * κ + κ ^ 2
        + 1 / 2 * ca * D + 3 / 2 * κ * D + κ * X - ca + κ - 3 / 2 * D - 1) * h2
        + (1 / 2 * d ^ 4 * sa ^ 2 * ca ^ 3 * k ^ 2 * X + 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 3 * k ^ 4 * X
        + 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 2 * k ^ 4 * X ^ 2
        - 1 / 2 * d ^ 4 * sa ^ 2 * ca ^ 2 * k ^ 2 * X + 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 2 * k ^ 4 * X
        - s ^ 2 * d ^ 2 * ca ^ 3 * κ * k ^ 2 - s ^ 2 * c ^ 2 * ca ^ 2 * k ^ 4
        - 1 / 2 * s ^ 2 * ca ^ 3 * κ ^ 2 * k ^ 2 * D - 1 / 2 * d ^ 4 * ca ^ 3 * κ ^ 2 * X
        - d ^ 2 * sa ^ 2 * ca ^ 3 * k ^ 2 * X + 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * X
        + 1 / 2 * d ^ 2 * ca ^ 3 * κ ^ 2 * k ^ 2 * X - 1 / 2 * sa ^ 2 * ca ^ 3 * k ^ 4 * X
        - 1 / 2 * d ^ 2 * ca ^ 3 * κ ^ 3 * D * X + 1 / 4 * d ^ 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * D * X
        - 1 / 2 * s ^ 2 * ca ^ 3 * κ * k ^ 2 * D * X
        + 1 / 4 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * D ^ 2 * X
        - 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X ^ 2 - 1 / 2 * sa ^ 2 * ca ^ 2 * k ^ 4 * X ^ 2
        - s ^ 2 * d ^ 2 * ca ^ 3 * k ^ 2 + s ^ 2 * d ^ 2 * ca ^ 2 * κ * k ^ 2
        + 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 - s ^ 2 * ca ^ 3 * κ * k ^ 2 * D
        + 1 / 4 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * D ^ 2 + 1 / 2 * d ^ 4 * ca ^ 2 * κ ^ 2 * X
        + d ^ 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * X + 1 / 2 * d ^ 2 * sa ^ 2 * ca * κ * k ^ 2 * X
        + 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X - 1 / 2 * sa ^ 2 * ca ^ 2 * k ^ 4 * X
        - 3 / 4 * d ^ 2 * sa ^ 2 * ca * k ^ 2 * D * X - 1 / 4 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * D * X
        + 1 / 4 * sa ^ 2 * ca ^ 2 * k ^ 2 * D ^ 2 * X + 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * D ^ 2 * X
        - 1 / 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * D * X ^ 2 + s ^ 2 * d ^ 2 * ca ^ 2 * k ^ 2
        - 1 / 2 * d ^ 2 * sa ^ 2 * ca ^ 2 * k ^ 2 + 1 / 2 * d ^ 2 * sa ^ 2 * ca * κ * k ^ 2
        + 2 * s ^ 2 * ca ^ 3 * κ * k ^ 2 - 1 / 2 * d ^ 2 * sa ^ 2 * ca * k ^ 2 * D
        - 1 / 2 * s ^ 2 * ca ^ 2 * κ * k ^ 2 * D - 1 / 4 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * D
        + 1 / 4 * sa ^ 2 * ca ^ 2 * k ^ 2 * D ^ 2 + 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * D ^ 2
        + 2 * d ^ 2 * ca ^ 3 * κ ^ 2 * X - 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 3 * X
        + s ^ 2 * ca ^ 3 * k ^ 2 * X - d ^ 2 * ca ^ 3 * k ^ 2 * X
        + 1 / 2 * sa ^ 2 * ca ^ 3 * k ^ 2 * X + 1 / 2 * d ^ 2 * sa ^ 2 * κ * k ^ 2 * X
        - 1 / 2 * sa ^ 2 * ca ^ 2 * κ * k ^ 2 * X - 1 / 2 * ca ^ 3 * κ ^ 2 * k ^ 2 * X
        - 1 / 4 * d ^ 2 * ca ^ 2 * κ ^ 2 * D * X + 1 / 2 * ca ^ 3 * κ ^ 3 * D * X
        + 1 / 4 * d ^ 2 * sa ^ 2 * k ^ 2 * D * X - 3 / 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * D * X
        - 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * D * X - 1 / 4 * ca ^ 2 * κ ^ 3 * D ^ 2 * X
        + 1 / 4 * sa ^ 2 * ca * k ^ 2 * D ^ 2 * X + 1 / 4 * sa ^ 2 * κ * k ^ 2 * D ^ 2 * X
        + 1 / 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * X ^ 2 + 1 / 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X ^ 2
        + 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 3 - 1 / 2 * d ^ 2 * sa ^ 2 * ca * k ^ 2
        + 3 * s ^ 2 * ca ^ 3 * k ^ 2 - d ^ 2 * ca ^ 3 * k ^ 2 + 1 / 2 * d ^ 2 * sa ^ 2 * κ * k ^ 2
        - 2 * s ^ 2 * ca ^ 2 * κ * k ^ 2 - 1 / 2 * sa ^ 2 * ca ^ 2 * κ * k ^ 2
        - 1 / 2 * d ^ 2 * sa ^ 2 * k ^ 2 * D - 1 / 2 * s ^ 2 * ca ^ 2 * k ^ 2 * D
        - 3 / 4 * sa ^ 2 * ca ^ 2 * k ^ 2 * D + 1 / 2 * s ^ 2 * ca * κ * k ^ 2 * D
        - 1 / 4 * sa ^ 2 * ca * κ * k ^ 2 * D + 3 / 2 * s ^ 2 * κ ^ 2 * k ^ 2 * D
        + 1 / 4 * ca ^ 2 * κ ^ 3 * D ^ 2 + 1 / 4 * sa ^ 2 * ca * k ^ 2 * D ^ 2
        + 1 / 4 * sa ^ 2 * κ * k ^ 2 * D ^ 2 - d ^ 2 * ca ^ 2 * κ ^ 2 * X
        - 1 / 2 * d ^ 2 * ca * κ ^ 3 * X - 1 / 2 * d ^ 2 * sa ^ 2 * k ^ 2 * X
        + 1 / 2 * sa ^ 2 * ca ^ 2 * k ^ 2 * X - 1 / 2 * sa ^ 2 * ca * κ * k ^ 2 * X
        - 1 / 2 * ca ^ 2 * κ ^ 2 * k ^ 2 * X + 3 / 4 * d ^ 2 * ca * κ ^ 2 * D * X
        + 3 / 2 * d ^ 2 * κ ^ 3 * D * X + 1 / 4 * ca ^ 2 * κ ^ 3 * D * X
        + 1 / 2 * sa ^ 2 * ca * k ^ 2 * D * X + 3 / 2 * s ^ 2 * κ * k ^ 2 * D * X
        - 1 / 4 * sa ^ 2 * κ * k ^ 2 * D * X - 1 / 4 * ca ^ 2 * κ ^ 2 * D ^ 2 * X
        - 1 / 4 * ca * κ ^ 3 * D ^ 2 * X - 1 / 4 * sa ^ 2 * k ^ 2 * D ^ 2 * X
        + 1 / 2 * ca ^ 2 * κ ^ 2 * D * X ^ 2 - 1 / 2 * d ^ 2 * ca ^ 2 * κ ^ 2
        + 1 / 2 * d ^ 2 * ca * κ ^ 3 - d ^ 2 * sa ^ 2 * k ^ 2 - 2 * s ^ 2 * ca ^ 2 * k ^ 2
        + sa ^ 2 * ca ^ 2 * k ^ 2 - s ^ 2 * ca * κ * k ^ 2 - 1 / 2 * sa ^ 2 * ca * κ * k ^ 2
        + s ^ 2 * κ ^ 2 * k ^ 2 - 1 / 2 * d ^ 2 * ca * κ ^ 2 * D - 1 / 4 * ca ^ 2 * κ ^ 3 * D
        + 1 / 2 * s ^ 2 * ca * k ^ 2 * D + 1 / 4 * sa ^ 2 * ca * k ^ 2 * D
        + 3 / 2 * s ^ 2 * κ * k ^ 2 * D - 1 / 4 * sa ^ 2 * κ * k ^ 2 * D
        + 1 / 4 * ca ^ 2 * κ ^ 2 * D ^ 2 + 1 / 4 * ca * κ ^ 3 * D ^ 2
        - 1 / 4 * sa ^ 2 * k ^ 2 * D ^ 2 - 3 / 2 * ca ^ 3 * κ ^ 2 * X + 1 / 2 * d ^ 2 * κ ^ 3 * X
        + 1 / 2 * ca ^ 2 * κ ^ 3 * X + ca ^ 3 * k ^ 2 * X + s ^ 2 * κ * k ^ 2 * X
        - 1 / 2 * sa ^ 2 * κ * k ^ 2 * X - ca ^ 2 * κ * k ^ 2 * X - 1 / 4 * d ^ 2 * κ ^ 2 * D * X
        + 1 / 2 * ca ^ 2 * κ ^ 2 * D * X + 1 / 4 * ca * κ ^ 3 * D * X
        + 1 / 2 * sa ^ 2 * k ^ 2 * D * X - 1 / 4 * ca * κ ^ 2 * D ^ 2 * X
        - 1 / 4 * κ ^ 3 * D ^ 2 * X - 1 / 2 * ca ^ 2 * κ ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca * κ ^ 2
        + 1 / 2 * d ^ 2 * κ ^ 3 - 1 / 2 * ca ^ 2 * κ ^ 3 - s ^ 2 * ca * k ^ 2
        + 1 / 2 * sa ^ 2 * ca * k ^ 2 + ca ^ 3 * k ^ 2 + s ^ 2 * κ * k ^ 2
        - 1 / 2 * sa ^ 2 * κ * k ^ 2 - 1 / 2 * d ^ 2 * κ ^ 2 * D - 3 / 4 * ca ^ 2 * κ ^ 2 * D
        - 1 / 4 * ca * κ ^ 3 * D - 3 / 2 * s ^ 2 * k ^ 2 * D + 5 / 4 * sa ^ 2 * k ^ 2 * D
        + 1 / 4 * ca * κ ^ 2 * D ^ 2 + 1 / 4 * κ ^ 3 * D ^ 2 + 1 / 2 * d ^ 2 * κ ^ 2 * X
        + 1 / 2 * ca ^ 2 * κ ^ 2 * X + 1 / 2 * ca * κ ^ 3 * X - 1 / 2 * ca * κ ^ 2 * D * X
        - 5 / 4 * κ ^ 3 * D * X + 1 / 4 * κ ^ 2 * D ^ 2 * X - d ^ 2 * κ ^ 2 + ca ^ 2 * κ ^ 2
        - 1 / 2 * ca * κ ^ 3 - s ^ 2 * k ^ 2 + 1 / 2 * sa ^ 2 * k ^ 2 + ca ^ 2 * k ^ 2
        + 1 / 4 * ca * κ ^ 2 * D - 1 / 4 * κ ^ 3 * D - 1 / 4 * κ ^ 2 * D ^ 2 - 1 / 2 * κ ^ 3 * X
        - 1 / 2 * κ ^ 2 * D * X + 1 / 2 * ca * κ ^ 2 - 1 / 2 * κ ^ 3 + 5 / 4 * κ ^ 2 * D
        + 1 / 2 * κ ^ 2) * ha1 + (-1 / 2 * d ^ 4 * ca ^ 5 * X - 1 / 2 * d ^ 2 * ca ^ 5 * k ^ 2 * X
        - 1 / 2 * d ^ 2 * ca ^ 4 * k ^ 2 * X ^ 2 + 1 / 2 * d ^ 4 * ca ^ 4 * X
        - 1 / 2 * d ^ 2 * ca ^ 4 * k ^ 2 * X + 1 / 2 * d ^ 4 * ca ^ 3 * X + d ^ 2 * ca ^ 5 * X
        - 1 / 2 * d ^ 2 * ca ^ 4 * κ * X + 1 / 2 * d ^ 2 * ca ^ 3 * k ^ 2 * X
        + 1 / 2 * ca ^ 5 * k ^ 2 * X - 1 / 4 * d ^ 2 * ca ^ 4 * D * X
        - 1 / 4 * ca ^ 4 * κ * D ^ 2 * X + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X ^ 2
        + 1 / 2 * ca ^ 4 * k ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca ^ 4 * κ - 1 / 4 * ca ^ 4 * κ * D ^ 2
        - 1 / 2 * d ^ 4 * ca ^ 2 * X - d ^ 2 * ca ^ 4 * X - 1 / 2 * d ^ 2 * ca ^ 3 * κ * X
        + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X + 1 / 2 * ca ^ 4 * k ^ 2 * X
        + 3 / 4 * d ^ 2 * ca ^ 3 * D * X + 1 / 4 * ca ^ 4 * κ * D * X - 1 / 4 * ca ^ 4 * D ^ 2 * X
        - 1 / 4 * ca ^ 3 * κ * D ^ 2 * X + 1 / 2 * ca ^ 4 * D * X ^ 2 + 1 / 2 * d ^ 2 * ca ^ 4
        - 1 / 2 * d ^ 2 * ca ^ 3 * κ + 1 / 2 * d ^ 2 * ca ^ 3 * D + 1 / 4 * ca ^ 4 * κ * D
        - 1 / 4 * ca ^ 4 * D ^ 2 - 1 / 4 * ca ^ 3 * κ * D ^ 2 - 1 / 2 * ca ^ 5 * X
        + 1 / 2 * ca ^ 4 * κ * X - 1 / 2 * ca ^ 3 * k ^ 2 * X + 3 / 2 * ca ^ 4 * D * X
        + 1 / 4 * ca ^ 3 * κ * D * X - 1 / 4 * ca ^ 3 * D ^ 2 * X - 1 / 2 * ca ^ 4 * X ^ 2
        - 1 / 2 * ca ^ 2 * k ^ 2 * X ^ 2 + 3 / 2 * d ^ 2 * ca ^ 3 + 1 / 2 * ca ^ 4 * κ
        + 1 / 2 * d ^ 2 * ca ^ 2 * D + 3 / 4 * ca ^ 4 * D + 1 / 4 * ca ^ 3 * κ * D
        - 1 / 4 * ca ^ 3 * D ^ 2 + 3 / 2 * d ^ 2 * ca ^ 2 * X - 1 / 2 * ca ^ 4 * X
        + 1 / 2 * d ^ 2 * ca * κ * X + 1 / 2 * ca ^ 3 * κ * X - 1 / 2 * ca ^ 2 * k ^ 2 * X
        - 3 / 4 * d ^ 2 * ca * D * X - 1 / 2 * ca ^ 3 * D * X + 1 / 2 * ca ^ 2 * D ^ 2 * X
        + 1 / 4 * ca * κ * D ^ 2 * X - 1 / 2 * ca ^ 2 * D * X ^ 2 + 1 / 2 * d ^ 2 * ca ^ 2 - ca ^ 4
        + 1 / 2 * d ^ 2 * ca * κ + 1 / 2 * ca ^ 3 * κ - 1 / 2 * d ^ 2 * ca * D - 1 / 4 * ca ^ 3 * D
        + 1 / 2 * ca ^ 2 * D ^ 2 + 1 / 4 * ca * κ * D ^ 2 - 1 / 2 * ca ^ 3 * X
        + 1 / 2 * d ^ 2 * κ * X + ca ^ 2 * κ * X + 1 / 4 * d ^ 2 * D * X - 2 * ca ^ 2 * D * X
        - 1 / 4 * ca * κ * D * X + 1 / 4 * ca * D ^ 2 * X + 1 / 4 * κ * D ^ 2 * X
        + 1 / 2 * ca ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca - 3 / 2 * ca ^ 3 + 1 / 2 * d ^ 2 * κ
        - 1 / 2 * d ^ 2 * D - 2 * ca ^ 2 * D - 1 / 4 * ca * κ * D + 1 / 4 * ca * D ^ 2
        + 1 / 4 * κ * D ^ 2 - 1 / 2 * d ^ 2 * X + 1 / 2 * ca ^ 2 * X - 1 / 2 * ca * κ * X
        + 1 / 2 * ca * D * X - 1 / 4 * κ * D * X - 1 / 4 * D ^ 2 * X - d ^ 2 - 1 / 2 * ca ^ 2
        - 1 / 2 * ca * κ + 1 / 4 * ca * D - 1 / 4 * κ * D - 1 / 4 * D ^ 2 - 1 / 2 * κ * X
        + 1 / 2 * D * X + 1 / 2 * ca - 1 / 2 * κ + 5 / 4 * D + 1 / 2) * ha2
        + (1 / 2 * d ^ 4 * ca ^ 3 * X + 1 / 2 * d ^ 2 * ca ^ 3 * k ^ 2 * X
        + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X ^ 2 - 1 / 2 * d ^ 4 * ca ^ 2 * X
        + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X - d ^ 2 * ca ^ 3 * X + 1 / 2 * d ^ 2 * ca ^ 2 * κ * X
        - 1 / 2 * ca ^ 3 * k ^ 2 * X + 1 / 4 * d ^ 2 * ca ^ 2 * D * X
        + 1 / 4 * ca ^ 2 * κ * D ^ 2 * X - 1 / 2 * ca ^ 2 * k ^ 2 * X ^ 2
        + 1 / 2 * d ^ 2 * ca ^ 2 * κ + 1 / 4 * ca ^ 2 * κ * D ^ 2 + d ^ 2 * ca ^ 2 * X
        + 1 / 2 * d ^ 2 * ca * κ * X - 1 / 2 * ca ^ 2 * k ^ 2 * X - 3 / 4 * d ^ 2 * ca * D * X
        - 1 / 4 * ca ^ 2 * κ * D * X + 1 / 4 * ca ^ 2 * D ^ 2 * X + 1 / 4 * ca * κ * D ^ 2 * X
        - 1 / 2 * ca ^ 2 * D * X ^ 2 - 1 / 2 * d ^ 2 * ca ^ 2 + 1 / 2 * d ^ 2 * ca * κ
        - 1 / 2 * d ^ 2 * ca * D - 1 / 4 * ca ^ 2 * κ * D + 1 / 4 * ca ^ 2 * D ^ 2
        + 1 / 4 * ca * κ * D ^ 2 + 1 / 2 * ca ^ 3 * X + 1 / 2 * d ^ 2 * κ * X
        - 1 / 2 * ca ^ 2 * κ * X + 1 / 4 * d ^ 2 * D * X - 3 / 2 * ca ^ 2 * D * X
        - 1 / 4 * ca * κ * D * X + 1 / 4 * ca * D ^ 2 * X + 1 / 4 * κ * D ^ 2 * X
        + 1 / 2 * ca ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca + 1 / 2 * d ^ 2 * κ - 1 / 2 * ca ^ 2 * κ
        - 1 / 2 * d ^ 2 * D - 3 / 4 * ca ^ 2 * D - 1 / 4 * ca * κ * D + 1 / 4 * ca * D ^ 2
        + 1 / 4 * κ * D ^ 2 - 1 / 2 * d ^ 2 * X + 1 / 2 * ca ^ 2 * X - 1 / 2 * ca * κ * X
        + 1 / 2 * ca * D * X - 1 / 4 * κ * D * X - 1 / 4 * D ^ 2 * X - d ^ 2 + ca ^ 2
        - 1 / 2 * ca * κ + 1 / 4 * ca * D - 1 / 4 * κ * D - 1 / 4 * D ^ 2 - 1 / 2 * κ * X
        + 1 / 2 * D * X + 1 / 2 * ca - 1 / 2 * κ + 5 / 4 * D + 1 / 2) * E1
        + (-1 / 2 * d ^ 4 * ca ^ 3 * X + 1 / 2 * d ^ 2 * ca ^ 3 * k ^ 2 * X
        - 1 / 2 * d ^ 2 * ca ^ 3 * κ * D * X - 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X ^ 2
        + 1 / 2 * d ^ 4 * ca ^ 2 * X + 1 / 2 * d ^ 2 * ca ^ 2 * k ^ 2 * X + 2 * d ^ 2 * ca ^ 3 * X
        - 1 / 2 * d ^ 2 * ca ^ 2 * κ * X - 1 / 2 * ca ^ 3 * k ^ 2 * X
        - 1 / 4 * d ^ 2 * ca ^ 2 * D * X + 1 / 2 * ca ^ 3 * κ * D * X
        - 1 / 4 * ca ^ 2 * κ * D ^ 2 * X + 1 / 2 * ca ^ 2 * k ^ 2 * X ^ 2
        + 1 / 2 * d ^ 2 * ca ^ 2 * κ + 1 / 4 * ca ^ 2 * κ * D ^ 2 - d ^ 2 * ca ^ 2 * X
        - 1 / 2 * d ^ 2 * ca * κ * X - 1 / 2 * ca ^ 2 * k ^ 2 * X + 3 / 4 * d ^ 2 * ca * D * X
        + 3 / 2 * d ^ 2 * κ * D * X + 1 / 4 * ca ^ 2 * κ * D * X - 1 / 4 * ca ^ 2 * D ^ 2 * X
        - 1 / 4 * ca * κ * D ^ 2 * X + 1 / 2 * ca ^ 2 * D * X ^ 2 - 1 / 2 * d ^ 2 * ca ^ 2
        + 1 / 2 * d ^ 2 * ca * κ - 1 / 2 * d ^ 2 * ca * D - 1 / 4 * ca ^ 2 * κ * D
        + 1 / 4 * ca ^ 2 * D ^ 2 + 1 / 4 * ca * κ * D ^ 2 - 3 / 2 * ca ^ 3 * X
        + 1 / 2 * d ^ 2 * κ * X + 1 / 2 * ca ^ 2 * κ * X - 1 / 4 * d ^ 2 * D * X
        + 1 / 2 * ca ^ 2 * D * X + 1 / 4 * ca * κ * D * X - 1 / 4 * ca * D ^ 2 * X
        - 1 / 4 * κ * D ^ 2 * X - 1 / 2 * ca ^ 2 * X ^ 2 - 1 / 2 * d ^ 2 * ca + 1 / 2 * d ^ 2 * κ
        - 1 / 2 * ca ^ 2 * κ - 1 / 2 * d ^ 2 * D - 3 / 4 * ca ^ 2 * D - 1 / 4 * ca * κ * D
        + 1 / 4 * ca * D ^ 2 + 1 / 4 * κ * D ^ 2 + 1 / 2 * d ^ 2 * X + 1 / 2 * ca ^ 2 * X
        + 1 / 2 * ca * κ * X - 1 / 2 * ca * D * X - 5 / 4 * κ * D * X + 1 / 4 * D ^ 2 * X - d ^ 2
        + ca ^ 2 - 1 / 2 * ca * κ + 1 / 4 * ca * D - 1 / 4 * κ * D - 1 / 4 * D ^ 2 - 1 / 2 * κ * X
        - 1 / 2 * D * X + 1 / 2 * ca - 1 / 2 * κ + 5 / 4 * D + 1 / 2) * E2 + (-d ^ 2 * ca ^ 3 * κ
        - 1 / 2 * ca ^ 3 * κ ^ 2 * D - 1 / 2 * ca ^ 3 * κ * D * X - d ^ 2 * ca ^ 3
        + d ^ 2 * ca ^ 2 * κ - ca ^ 3 * κ * D + d ^ 2 * ca ^ 2 + 2 * ca ^ 3 * κ
        - 1 / 2 * ca ^ 2 * κ * D + ca ^ 3 * X + 3 * ca ^ 3 - 2 * ca ^ 2 * κ - 1 / 2 * ca ^ 2 * D
        + 1 / 2 * ca * κ * D + 3 / 2 * κ ^ 2 * D + 3 / 2 * κ * D * X - 2 * ca ^ 2 - ca * κ + κ ^ 2
        + 1 / 2 * ca * D + 3 / 2 * κ * D + κ * X - ca + κ - 3 / 2 * D - 1) * hDdef
        + (d ^ 4 * ca ^ 5 * κ + 1 / 2 * d ^ 2 * ca ^ 5 * κ ^ 2 * D + d ^ 2 * ca ^ 4 * κ * k ^ 2 * X
        + d ^ 4 * ca ^ 5 - d ^ 4 * ca ^ 4 * κ - d ^ 2 * ca ^ 5 * k ^ 2 + d ^ 2 * ca ^ 5 * κ * D
        + d ^ 2 * ca ^ 4 * k ^ 2 * X - d ^ 4 * ca ^ 3 * κ - 3 * d ^ 2 * ca ^ 5 * κ
        + d ^ 2 * ca ^ 4 * κ ^ 2 + d ^ 2 * ca ^ 4 * k ^ 2 + 1 / 2 * d ^ 2 * ca ^ 4 * κ * D
        - 1 / 2 * d ^ 2 * ca ^ 3 * κ ^ 2 * D - 1 / 2 * ca ^ 5 * κ ^ 2 * D
        + 1 / 2 * ca ^ 4 * κ ^ 2 * D ^ 2 + d ^ 2 * ca ^ 3 * k ^ 2 * X
        - d ^ 2 * ca ^ 2 * κ * k ^ 2 * X - ca ^ 4 * κ * k ^ 2 * X - d ^ 4 * ca ^ 3
        - 4 * d ^ 2 * ca ^ 5 + d ^ 4 * ca ^ 2 * κ + 3 * d ^ 2 * ca ^ 4 * κ + d ^ 2 * ca ^ 3 * κ ^ 2
        + d ^ 2 * ca ^ 3 * k ^ 2 + ca ^ 5 * k ^ 2 + 1 / 2 * d ^ 2 * ca ^ 4 * D
        - 3 / 2 * d ^ 2 * ca ^ 3 * κ * D - ca ^ 5 * κ * D - 3 / 2 * d ^ 2 * ca ^ 2 * κ ^ 2 * D
        - 1 / 2 * ca ^ 4 * κ ^ 2 * D + ca ^ 4 * κ * D ^ 2 + 1 / 2 * ca ^ 3 * κ ^ 2 * D ^ 2
        - ca ^ 4 * k ^ 2 * X - ca ^ 4 * κ * D * X + 4 * d ^ 2 * ca ^ 3 * κ + 2 * ca ^ 5 * κ
        - d ^ 2 * ca ^ 2 * κ ^ 2 - ca ^ 4 * κ ^ 2 - d ^ 2 * ca ^ 2 * k ^ 2
        - 1 / 2 * d ^ 2 * ca ^ 3 * D - 3 * d ^ 2 * ca ^ 2 * κ * D - 5 / 2 * ca ^ 4 * κ * D
        + 1 / 2 * ca ^ 4 * D ^ 2 + 3 / 2 * ca ^ 3 * κ * D ^ 2 + ca ^ 4 * κ * X - ca ^ 3 * k ^ 2 * X
        + ca ^ 2 * κ * k ^ 2 * X - ca ^ 4 * D * X + 2 * d ^ 2 * ca ^ 3 + 3 * ca ^ 5
        - 3 * d ^ 2 * ca ^ 2 * κ - ca ^ 4 * κ - d ^ 2 * ca * κ ^ 2 - ca ^ 3 * κ ^ 2 - ca ^ 3 * k ^ 2
        - d ^ 2 * ca ^ 2 * D - 2 * ca ^ 4 * D + 3 / 2 * d ^ 2 * ca * κ * D
        + 3 / 2 * d ^ 2 * κ ^ 2 * D + 3 / 2 * ca ^ 2 * κ ^ 2 * D + 1 / 2 * ca ^ 3 * D ^ 2
        - 1 / 2 * ca * κ ^ 2 * D ^ 2 + ca ^ 4 * X - ca ^ 3 * D * X + ca ^ 2 * κ * D * X
        - d ^ 2 * ca ^ 2 + ca ^ 4 + d ^ 2 * ca * κ - 3 * ca ^ 3 * κ + 1 / 2 * d ^ 2 * ca * D
        - 2 * ca ^ 3 * D - 1 / 2 * d ^ 2 * κ * D + 5 * ca ^ 2 * κ * D + 1 / 2 * ca * κ ^ 2 * D
        - 1 / 2 * κ ^ 2 * D ^ 2 + ca ^ 3 * X - ca ^ 2 * κ * X - d ^ 2 * ca + ca ^ 3 + d ^ 2 * κ
        + ca * κ ^ 2 - 3 / 2 * d ^ 2 * D + 3 * ca ^ 2 * D - 3 / 2 * ca * κ * D - κ ^ 2 * D
        - 1 / 2 * ca * D ^ 2 + 1 / 2 * κ * D ^ 2 - d ^ 2 - ca * κ + ca * D - κ * D + 3 / 2 * D ^ 2
        + D) * hX

/-- DLMF 22.9.11: cyclic identity (two points, rank 3 (both signs)), at points where
the functions are finite. -/
@[dlmf 22.9.E11]
theorem jacobiCyclicD_sq_mul_two_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 2 z k) k) :
    jacobiCyclicD 2 1 2 z k ^ 2 * jacobiCyclicD 2 2 2 z k + jacobiCyclicD 2 2 2 z k ^ 2 *
      jacobiCyclicD 2 1 2 z k = jacobiComodulus k * (jacobiCyclicD 2 1 2 z k +
        jacobiCyclicD 2 2 2 z k) ∧
    jacobiCyclicD 2 1 2 z k ^ 2 * jacobiCyclicD 2 2 2 z k - jacobiCyclicD 2 2 2 z k ^ 2 *
      jacobiCyclicD 2 1 2 z k = jacobiComodulus k * (jacobiCyclicD 2 1 2 z k -
        jacobiCyclicD 2 2 2 z k) := by
  obtain ⟨a1, a2⟩ := jacobiCyclicArg_two_two k z
  have hn := hreg2 1
  have hn2 := hreg2 2
  rw [a1] at hn; rw [a2] at hn2
  have hd := jacobiPQ_ne_zero (by decide) (isJacobiRegular_d_of_n_add_completeEllipticK hk hn2) hn
  obtain ⟨v1, v2, v3⟩ := jacobiSnCnDnk_add_completeEllipticK hk hn
  obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
  have hkp := jacobiComodulus_sq k
  simp only [jacobiCyclicD, a1, a2, v3]
  change jacobiDn z k ≠ 0 at hd
  constructor <;> field_simp

/-- DLMF 22.9.12: cyclic identity (two points, rank 3), at points where the functions
are finite. -/
@[dlmf 22.9.E12]
theorem jacobiCyclicC_mul_S_mul_D_two_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg2 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 2 m 2 z k) k) :
    jacobiCyclicC 2 1 2 z k * jacobiCyclicS 2 1 2 z k * jacobiCyclicD 2 2 2 z k +
      jacobiCyclicC 2 2 2 z k * jacobiCyclicS 2 2 2 z k * jacobiCyclicD 2 1 2 z k = 0 := by
  obtain ⟨a1, a2⟩ := jacobiCyclicArg_two_two k z
  have hn := hreg2 1
  have hn2 := hreg2 2
  rw [a1] at hn; rw [a2] at hn2
  have hd := jacobiPQ_ne_zero (by decide) (isJacobiRegular_d_of_n_add_completeEllipticK hk hn2) hn
  obtain ⟨v1, v2, v3⟩ := jacobiSnCnDnk_add_completeEllipticK hk hn
  simp only [jacobiCyclicS, jacobiCyclicC, jacobiCyclicD, a1, a2, v1, v2, v3]
  change jacobiDn z k ≠ 0 at hd
  field_simp; ring

/-- DLMF 22.9.13: cyclic identity (three points, rank 3), at points where the
functions are finite. -/
@[dlmf 22.9.E7, dlmf 22.9.E13]
theorem jacobiCyclicS_triple_prod_three_points {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ)
    (hreg4 : ∀ m : ℕ, IsJacobiRegular .n (jacobiCyclicArg 4 m 3 z k) k) :
    jacobiCyclicS 4 1 3 z k * jacobiCyclicS 4 2 3 z k * jacobiCyclicS 4 3 3 z k = -(1 /
      (1 - jacobiCyclicKappa k ^ 2)) * (jacobiCyclicS 4 1 3 z k + jacobiCyclicS 4 2 3 z k +
        jacobiCyclicS 4 3 3 z k) := by
  have V := jacobiCyclicArg_four_three_values hk z hreg4
  have W := jacobiSnCnDnk_two_mul_completeEllipticK_div_three hk
  simp only at V W
  obtain ⟨hn, hD, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := V
  obtain ⟨hna, -, hsa, -, -, -, -, E1, E2⟩ := W
  obtain ⟨h1, h2⟩ := jacobi_sq_sum hk hn
  obtain ⟨ha1, ha2⟩ := jacobi_sq_sum hk hna
  have hκ := jacobiDn_two_mul_completeEllipticK_div_three_ne_zero hk
  have hk0 : k ≠ 0 := ne_zero_of_mem_jacobiModulusDomain hk
  simp only [jacobiCyclicKappa, e1, e4, e7]
  generalize jacobiSn z k = s at *
  generalize jacobiCn z k = c at *
  generalize jacobiDn z k = d at *
  generalize jacobiSn (2 * completeEllipticK k / 3) k = sa at *
  generalize jacobiCn (2 * completeEllipticK k / 3) k = ca at *
  generalize jacobiDn (2 * completeEllipticK k / 3) k = κ at *
  generalize hDdef : 1 - k ^ 2 * s ^ 2 * sa ^ 2 = D at hD ⊢
  have hE : 1 - κ ^ 2 ≠ 0 := by
    intro h; apply hsa; have : k ^ 2 * sa ^ 2 = 0 := by linear_combination ha2 + h
    simpa [hk0] using this
  have hF : 1 + κ ≠ 0 := by
    intro h; apply hE; have : κ = -1 := by linear_combination h
    rw [this]; ring
  have hX := mul_inv_cancel₀ hκ
  generalize κ⁻¹ = X at hX
  field_simp
  linear_combination (-s * d ^ 2 * ca ^ 4 * κ * k ^ 2 * X + s * ca ^ 4 * κ ^ 3 * k ^ 2 * X
      + 2 * s * d ^ 2 * ca ^ 2 * κ * k ^ 2 * X - s * ca ^ 2 * κ ^ 3 * k ^ 2 * X - s * ca ^ 2 * κ ^ 4
      - s * d ^ 2 * κ * k ^ 2 * X + s * ca ^ 2 * κ ^ 2) * h1 + (-1 / 2 * s * ca ^ 4 * κ ^ 2
      - 1 / 2 * s * ca ^ 4 * κ * X - s * ca ^ 4 * κ - s * ca ^ 3 * κ * D + 1 / 2 * s * ca ^ 3 * κ
      - s * ca ^ 3 * D + s * ca ^ 2 * κ * D + 1 / 2 * s * ca ^ 3 + 1 / 2 * s * ca ^ 2 * κ
      + s * ca ^ 2 * D + s * ca * κ * D + 1 / 2 * s * ca ^ 2 - 1 / 2 * s * ca * κ
      + 1 / 2 * s * κ ^ 2 + s * ca * D - s * κ * D + 1 / 2 * s * κ * X - 1 / 2 * s * ca
      + 1 / 2 * s * κ - s * D - 1 / 2 * s) * h2 + (s ^ 3 * d ^ 2 * ca ^ 2 * κ * k ^ 2 * X
      + s * c ^ 2 * d ^ 2 * ca ^ 2 * κ * k ^ 2 * X - s ^ 3 * ca ^ 2 * κ ^ 3 * k ^ 2 * X
      - s * c ^ 2 * ca ^ 2 * κ ^ 3 * k ^ 2 * X + 1 / 2 * s * d ^ 2 * sa ^ 2 * ca * κ * k ^ 2 * X
      - 1 / 2 * s * d ^ 2 * sa ^ 2 * ca * k ^ 2 * D * X
      + 1 / 2 * s * d ^ 2 * sa ^ 2 * ca * κ * k ^ 2 + 1 / 2 * s ^ 3 * ca ^ 2 * κ ^ 2 * k ^ 2
      + 1 / 2 * s * d ^ 2 * ca ^ 2 * κ ^ 3 * X + 1 / 4 * s * d ^ 2 * sa ^ 2 * ca * k ^ 2 * X
      - s ^ 3 * d ^ 2 * κ * k ^ 2 * X - s * c ^ 2 * d ^ 2 * κ * k ^ 2 * X
      + 1 / 2 * s * d ^ 2 * sa ^ 2 * κ * k ^ 2 * X + 1 / 2 * s ^ 3 * ca ^ 2 * κ * k ^ 2 * X
      - s * d ^ 2 * ca ^ 2 * κ * k ^ 2 * X + s * ca ^ 2 * κ ^ 3 * k ^ 2 * X
      + 1 / 2 * s * d ^ 2 * sa ^ 2 * k ^ 2 * D * X + 1 / 4 * s * sa ^ 2 * ca * κ * k ^ 2 * D * X
      + 1 / 2 * s * d ^ 2 * sa ^ 2 * κ * k ^ 2 + s ^ 3 * ca ^ 2 * κ * k ^ 2
      + s ^ 3 * ca * κ * k ^ 2 * D + 1 / 4 * s * sa ^ 2 * ca * κ * k ^ 2 * D
      - 1 / 2 * s * d ^ 2 * ca * κ ^ 3 * X - 1 / 4 * s * d ^ 2 * sa ^ 2 * k ^ 2 * X
      - 1 / 4 * s * sa ^ 2 * ca * κ * k ^ 2 * X + 1 / 2 * s * d ^ 2 * ca * κ ^ 2 * D * X
      - 1 / 4 * s * sa ^ 2 * ca * k ^ 2 * D * X + 1 / 4 * s * sa ^ 2 * κ * k ^ 2 * D * X
      - 1 / 2 * s * sa ^ 2 * k ^ 2 * D ^ 2 * X + s * c ^ 2 * d ^ 2 * κ ^ 2
      + 1 / 2 * s * d ^ 2 * ca * κ ^ 3 - 1 / 2 * s * d ^ 2 * sa ^ 2 * k ^ 2
      - 1 / 2 * s ^ 3 * ca * κ * k ^ 2 - 1 / 4 * s * sa ^ 2 * ca * κ * k ^ 2
      + 1 / 2 * s ^ 3 * κ ^ 2 * k ^ 2 + s ^ 3 * ca * k ^ 2 * D - 3 / 4 * s * sa ^ 2 * ca * k ^ 2 * D
      - s ^ 3 * κ * k ^ 2 * D + 1 / 4 * s * sa ^ 2 * κ * k ^ 2 * D
      - 1 / 2 * s * sa ^ 2 * k ^ 2 * D ^ 2 - 1 / 4 * s * d ^ 2 * ca * κ ^ 2 * X
      - 1 / 2 * s * ca ^ 2 * κ ^ 3 * X + 1 / 2 * s ^ 3 * κ * k ^ 2 * X + s * d ^ 2 * κ * k ^ 2 * X
      - 1 / 4 * s * sa ^ 2 * κ * k ^ 2 * X - 1 / 2 * s * d ^ 2 * κ ^ 2 * D * X
      - 1 / 4 * s * ca * κ ^ 3 * D * X + 1 / 4 * s * sa ^ 2 * k ^ 2 * D * X
      + 1 / 2 * s * d ^ 2 * κ ^ 3 - 1 / 2 * s ^ 3 * ca * k ^ 2 + 1 / 4 * s * sa ^ 2 * ca * k ^ 2
      + 1 / 2 * s ^ 3 * κ * k ^ 2 - 1 / 4 * s * sa ^ 2 * κ * k ^ 2 + 1 / 4 * s * ca * κ ^ 3 * D
      - s ^ 3 * k ^ 2 * D + 3 / 4 * s * sa ^ 2 * k ^ 2 * D + 1 / 4 * s * d ^ 2 * κ ^ 2 * X
      + 1 / 4 * s * ca * κ ^ 3 * X + 1 / 4 * s * ca * κ ^ 2 * D * X - 1 / 4 * s * κ ^ 3 * D * X
      + 1 / 2 * s * κ ^ 2 * D ^ 2 * X - s * c ^ 2 * d ^ 2 - 1 / 2 * s * d ^ 2 * κ ^ 2
      - 1 / 4 * s * ca * κ ^ 3 - 1 / 2 * s ^ 3 * k ^ 2 + 1 / 4 * s * sa ^ 2 * k ^ 2
      - 3 / 4 * s * ca * κ ^ 2 * D + 1 / 4 * s * κ ^ 3 * D - 1 / 2 * s * κ ^ 2 * D ^ 2
      - 1 / 4 * s * κ ^ 3 * X - 1 / 4 * s * κ ^ 2 * D * X + 1 / 4 * s * ca * κ ^ 2
      - 1 / 4 * s * κ ^ 3 + 3 / 4 * s * κ ^ 2 * D + 1 / 4 * s * κ ^ 2) * ha1
      + (-s * c ^ 2 * d ^ 2 * ca ^ 2 * κ * X + s * c ^ 2 * ca ^ 2 * κ ^ 3 * X
      - 1 / 2 * s * d ^ 2 * ca ^ 3 * κ * X + 1 / 2 * s * d ^ 2 * ca ^ 3 * D * X
      - 1 / 2 * s * d ^ 2 * ca ^ 3 * κ - 1 / 4 * s * d ^ 2 * ca ^ 3 * X + s * c ^ 2 * d ^ 2 * κ * X
      + 1 / 2 * s * d ^ 2 * ca ^ 2 * κ * X - s * ca ^ 2 * κ ^ 3 * X
      - 1 / 2 * s * d ^ 2 * ca ^ 2 * D * X - 1 / 4 * s * ca ^ 3 * κ * D * X
      - 1 / 2 * s * d ^ 2 * ca ^ 2 * κ - 1 / 4 * s * ca ^ 3 * κ * D + 1 / 4 * s * d ^ 2 * ca ^ 2 * X
      + 1 / 2 * s * d ^ 2 * ca * κ * X + 1 / 4 * s * ca ^ 3 * κ * X - 1 / 2 * s * d ^ 2 * ca * D * X
      + 1 / 4 * s * ca ^ 3 * D * X - 1 / 4 * s * ca ^ 2 * κ * D * X + 1 / 2 * s * ca ^ 2 * D ^ 2 * X
      + 1 / 2 * s * d ^ 2 * ca ^ 2 + 1 / 2 * s * d ^ 2 * ca * κ + 1 / 4 * s * ca ^ 3 * κ
      + 3 / 4 * s * ca ^ 3 * D - 1 / 4 * s * ca ^ 2 * κ * D + 1 / 2 * s * ca ^ 2 * D ^ 2
      + 1 / 4 * s * d ^ 2 * ca * X - 1 / 2 * s * d ^ 2 * κ * X + 1 / 4 * s * ca ^ 2 * κ * X
      + 1 / 2 * s * d ^ 2 * D * X - 1 / 4 * s * ca ^ 2 * D * X + 1 / 4 * s * ca * κ * D * X
      - 1 / 4 * s * ca ^ 3 + 1 / 2 * s * d ^ 2 * κ + 1 / 4 * s * ca ^ 2 * κ - 3 / 4 * s * ca ^ 2 * D
      + 1 / 4 * s * ca * κ * D - 1 / 4 * s * d ^ 2 * X - 1 / 4 * s * ca * κ * X
      - 1 / 4 * s * ca * D * X + 1 / 4 * s * κ * D * X - 1 / 2 * s * D ^ 2 * X - 1 / 2 * s * d ^ 2
      - 1 / 4 * s * ca ^ 2 - 1 / 4 * s * ca * κ - 3 / 4 * s * ca * D + 1 / 4 * s * κ * D
      - 1 / 2 * s * D ^ 2 - 1 / 4 * s * κ * X + 1 / 4 * s * D * X + 1 / 4 * s * ca - 1 / 4 * s * κ
      + 3 / 4 * s * D + 1 / 4 * s) * ha2 + (1 / 2 * s * d ^ 2 * ca * κ * X
      - 1 / 2 * s * d ^ 2 * ca * D * X + 1 / 2 * s * d ^ 2 * ca * κ + 1 / 4 * s * d ^ 2 * ca * X
      + 1 / 2 * s * d ^ 2 * κ * X + 1 / 2 * s * d ^ 2 * D * X + 1 / 4 * s * ca * κ * D * X
      + 1 / 2 * s * d ^ 2 * κ + 1 / 4 * s * ca * κ * D - 1 / 4 * s * d ^ 2 * X
      - 1 / 4 * s * ca * κ * X - 1 / 4 * s * ca * D * X + 1 / 4 * s * κ * D * X
      - 1 / 2 * s * D ^ 2 * X - 1 / 2 * s * d ^ 2 - 1 / 4 * s * ca * κ - 3 / 4 * s * ca * D
      + 1 / 4 * s * κ * D - 1 / 2 * s * D ^ 2 - 1 / 4 * s * κ * X + 1 / 4 * s * D * X
      + 1 / 4 * s * ca - 1 / 4 * s * κ + 3 / 4 * s * D + 1 / 4 * s) * E1
      + (1 / 2 * s * d ^ 2 * ca ^ 2 * κ * X - 1 / 2 * s * d ^ 2 * ca * κ * X
      + 1 / 2 * s * d ^ 2 * ca * D * X + 1 / 2 * s * d ^ 2 * ca * κ - 1 / 4 * s * d ^ 2 * ca * X
      - 1 / 2 * s * ca ^ 2 * κ * X - 1 / 2 * s * d ^ 2 * D * X - 1 / 4 * s * ca * κ * D * X
      + 1 / 2 * s * d ^ 2 * κ + 1 / 4 * s * ca * κ * D + 1 / 4 * s * d ^ 2 * X
      + 1 / 4 * s * ca * κ * X + 1 / 4 * s * ca * D * X - 1 / 4 * s * κ * D * X
      + 1 / 2 * s * D ^ 2 * X - 1 / 2 * s * d ^ 2 - 1 / 4 * s * ca * κ - 3 / 4 * s * ca * D
      + 1 / 4 * s * κ * D - 1 / 2 * s * D ^ 2 - 1 / 4 * s * κ * X - 1 / 4 * s * D * X
      + 1 / 4 * s * ca - 1 / 4 * s * κ + 3 / 4 * s * D + 1 / 4 * s) * E2
      + (s * d ^ 2 * ca ^ 2 * κ * X - s * ca ^ 2 * κ ^ 3 * X + 1 / 2 * s * ca ^ 2 * κ ^ 2
      - s * d ^ 2 * κ * X + 1 / 2 * s * ca ^ 2 * κ * X + s * ca ^ 2 * κ + s * ca * κ * D
      - 1 / 2 * s * ca * κ + 1 / 2 * s * κ ^ 2 + s * ca * D - s * κ * D + 1 / 2 * s * κ * X
      - 1 / 2 * s * ca + 1 / 2 * s * κ - s * D - 1 / 2 * s) * hDdef
      + (s * c ^ 2 * d ^ 2 * ca ^ 2 * κ ^ 2 - 1 / 2 * s * d ^ 2 * ca ^ 4 * κ ^ 2
      - s * c ^ 2 * ca ^ 2 * κ ^ 4 - s * d ^ 2 * ca ^ 4 * κ + s * d ^ 2 * ca ^ 3 * κ ^ 2
      - s * d ^ 2 * ca ^ 3 * κ * D - s * c ^ 2 * d ^ 2 * ca ^ 2 + 3 / 2 * s * d ^ 2 * ca ^ 3 * κ
      - s * c ^ 2 * d ^ 2 * κ ^ 2 + s * c ^ 2 * ca ^ 2 * κ ^ 2 + 1 / 2 * s * ca ^ 4 * κ ^ 2
      + s * ca ^ 2 * κ ^ 4 - s * d ^ 2 * ca ^ 3 * D + s * d ^ 2 * ca ^ 2 * κ * D
      + 1 / 2 * s * ca ^ 3 * κ ^ 2 * D + 1 / 2 * s * d ^ 2 * ca ^ 3 + 1 / 2 * s * d ^ 2 * ca ^ 2 * κ
      + s * ca ^ 4 * κ - s * d ^ 2 * ca * κ ^ 2 - 1 / 2 * s * ca ^ 3 * κ ^ 2
      + s * d ^ 2 * ca ^ 2 * D + s * d ^ 2 * ca * κ * D - 1 / 2 * s * ca ^ 2 * κ ^ 2 * D
      - s * ca ^ 2 * κ * D ^ 2 + s * c ^ 2 * d ^ 2 - 1 / 2 * s * d ^ 2 * ca ^ 2
      + 1 / 2 * s * d ^ 2 * ca * κ - 1 / 2 * s * ca ^ 3 * κ + 1 / 2 * s * d ^ 2 * κ ^ 2
      - 1 / 2 * s * ca ^ 2 * κ ^ 2 + s * d ^ 2 * ca * D - 1 / 2 * s * ca ^ 3 * D - s * d ^ 2 * κ * D
      + 3 / 2 * s * ca ^ 2 * κ * D - 1 / 2 * s * ca * κ ^ 2 * D - s * ca ^ 2 * D ^ 2
      - 1 / 2 * s * d ^ 2 * ca + 1 / 2 * s * d ^ 2 * κ + 1 / 2 * s * ca * κ ^ 2 - s * d ^ 2 * D
      + 1 / 2 * s * ca ^ 2 * D + s * ca * κ * D - 1 / 2 * s * κ ^ 2 * D - s * ca * D ^ 2
      + s * κ * D ^ 2 - 1 / 2 * s * d ^ 2 - 1 / 2 * s * ca * κ + 1 / 2 * s * ca * D
      - 1 / 2 * s * κ * D + 1 / 2 * s * D) * hX

end DLMF.JacobiElliptic
end
end
