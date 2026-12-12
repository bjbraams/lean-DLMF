/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Noninteger.SmallQ
import all DLMF.Mathieu.Noninteger.SmallQCoefficients
import DLMF.Mathieu.Noninteger.Eigenfunctions

/-!
# Power series of the noninteger-order Mathieu eigenvalue

The quotient recurrence gives the two adjacent-mode contributions to the central eigenvalue.
Expanding their resolvents and substituting the resulting eigenvalue displacement yields
the coefficients through degree six.
-/

noncomputable section

open Complex Filter Asymptotics
open scoped Topology Real

namespace DLMF.Mathieu

/-- A higher power is bounded by a lower power near zero coupling. -/
private theorem isBigO_pow_at_zero_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun q : ℂ => q ^ n) =O[𝓝 0] (fun q : ℂ => q ^ m) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  simp only [norm_pow, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) hq.le hmn

/-- The noninteger condition is preserved on negating the order. -/
private theorem nonintegerOrder_neg {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∀ m : ℤ, (m : ℂ) ≠ -ν := fun m h =>
  hν (-m) (by rw [Int.cast_neg, h, neg_neg])

/-- Reversing the Fourier index is equivalent to negating the order. -/
private theorem mathieuModeRatio_neg_order {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (m : ℤ) (q : ℂ) :
    mathieuModeRatio (-ν) m q = mathieuModeRatio ν (-m) q := by
  simp only [mathieuModeRatio, mathieuMeCoeff_of_not_int hν,
    mathieuMeCoeff_of_not_int (nonintegerOrder_neg hν), mathieuLambdaData_neg_nu, neg_zero]

/-- The central eigenvalue shift from the unperturbed mode. -/
private def mathieuEigenvalueShift (ν q : ℂ) : ℂ := mathieuLambda ν q - ν ^ 2

/-- Effect of negating the order on the eigenvalue shift. -/
private theorem mathieuEigenvalueShift_neg_order {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (q : ℂ) :
    mathieuEigenvalueShift (-ν) q = mathieuEigenvalueShift ν q := by
  rw [mathieuEigenvalueShift, mathieuEigenvalueShift, (mathieuLambda_neg_q_and_neg_nu hν q).2,
    neg_sq]

/-- The recurrence at the second positive mode after substituting its two neighbors. -/
private theorem eventually_mathieuModeRatio_two_eq {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∀ᶠ q in 𝓝 (0 : ℂ),
      mathieuModeRatio ν 2 q = mathieuModeResolvent ν 2 q * q ^ 2 *
        (mathieuModeResolvent ν 1 q +
          (mathieuModeResolvent ν 1 q + mathieuModeResolvent ν 3 q) * mathieuModeRatio ν 2 q +
          mathieuModeResolvent ν 3 q * mathieuModeRatio ν 4 q) := by
  filter_upwards [eventually_mathieuModeRatio_eq_resolvent_mul hν (m := 1) (by norm_num),
    eventually_mathieuModeRatio_eq_resolvent_mul hν (m := 2) (by norm_num),
    eventually_mathieuModeRatio_eq_resolvent_mul hν (m := 3) (by norm_num),
    eventually_mathieuModeRatio_center hν] with q h1 h2 h3 h0
  norm_num only [Int.reduceAdd, Int.reduceSub] at h1 h2 h3
  nth_rw 1 [h2]
  rw [h1, h3, h0]
  ring

/-- The second positive ratio is determined to fourth order by three neighboring resolvents. -/
private theorem mathieuModeRatio_two_sub_resolvent_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    let Z := mathieuModeResolvent ν
    (fun q : ℂ => mathieuModeRatio ν 2 q -
      (q ^ 2 * Z 2 q * Z 1 q + q ^ 4 * (Z 2 q) ^ 2 * (Z 1 q + Z 3 q) * Z 1 q))
      =O[𝓝 0] (fun q : ℂ => q ^ 6) := by
  intro Z
  let R := mathieuModeRatio ν
  let B (q : ℂ) := Z 2 q * q ^ 2
  let L (q : ℂ) := Z 1 q + Z 3 q
  let T (q : ℂ) := Z 3 q * R 4 q
  let E (q : ℂ) := R 2 q - B q * Z 1 q
  have hZ (j : ℤ) (hj : j ≠ 0) : Z j =O[𝓝 0] (fun q : ℂ => q ^ (0 : ℕ)) :=
    mathieuModeResolvent_isBigO_zero hν hj
  have hB : B =O[𝓝 0] (fun q : ℂ => q ^ 2) := by
    simpa only [zero_add] using
      isBigO_mul_pow_at_zero (hZ 2 (by norm_num)) (isBigO_refl (fun q : ℂ => q ^ 2) (𝓝 0))
  have hL : L =O[𝓝 0] (fun q : ℂ => q ^ (0 : ℕ)) := (hZ 1 (by norm_num)).add (hZ 3 (by norm_num))
  have hR (j : ℤ) : R j =O[𝓝 0] (fun q : ℂ => q ^ j.natAbs) := mathieuModeRatio_isBigO_zero hν j
  have hT : T =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
    simpa only [zero_add, show Int.natAbs (4 : ℤ) = 4 by decide] using
      isBigO_mul_pow_at_zero (hZ 3 (by norm_num)) (hR 4)
  have hLR : (fun q => L q * R 2 q) =O[𝓝 0] (fun q : ℂ => q ^ 2) := by
    simpa only [zero_add, show Int.natAbs (2 : ℤ) = 2 by decide] using
      isBigO_mul_pow_at_zero hL (hR 2)
  have hE : E =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
    refine (isBigO_mul_pow_at_zero hB (hLR.add (hT.trans
      (isBigO_pow_at_zero_of_le (by norm_num : 2 ≤ 4))))).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_mathieuModeRatio_two_eq hν] with q hq
    change B q * (L q * R 2 q + T q) = R 2 q - B q * Z 1 q
    calc
      _ = B q * (Z 1 q + L q * R 2 q + T q) - B q * Z 1 q := by ring
      _ = _ := by
        dsimp only [B, L, T, Z, R]
        rw [← hq]
  have hLE : (fun q => L q * E q) =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
    simpa only [zero_add] using isBigO_mul_pow_at_zero hL hE
  refine (isBigO_mul_pow_at_zero hB (hLE.add hT)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_mathieuModeRatio_two_eq hν] with q hq
  change B q * (L q * E q + T q) = _
  calc
    _ = B q * (Z 1 q + L q * R 2 q + T q) -
        (B q * Z 1 q + (B q) ^ 2 * L q * Z 1 q) := by
      dsimp only [E]
      ring
    _ = _ := by
      dsimp only [B, L, T, Z, R]
      rw [← hq]
      ring

/-- The positive contribution to the central recurrence through order six in the resolvents. -/
private theorem mathieuModeRatio_one_sub_resolvent_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    let Z := mathieuModeResolvent ν
    (fun q : ℂ => q * mathieuModeRatio ν 1 q -
      (q ^ 2 * Z 1 q + q ^ 4 * (Z 1 q) ^ 2 * Z 2 q +
        q ^ 6 * (Z 1 q) ^ 2 * (Z 2 q) ^ 2 * (Z 1 q + Z 3 q)))
      =O[𝓝 0] (fun q : ℂ => q ^ 8) := by
  intro Z
  have hZq : (fun q : ℂ => Z 1 q * q ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 2) := by
    simpa only [zero_add] using
      isBigO_mul_pow_at_zero (mathieuModeResolvent_isBigO_zero hν (m := 1) (by norm_num))
        (isBigO_refl (fun q : ℂ => q ^ 2) (𝓝 0))
  refine (isBigO_mul_pow_at_zero hZq (mathieuModeRatio_two_sub_resolvent_isBigO_zero hν)).congr'
    ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_mathieuModeRatio_eq_resolvent_mul hν (m := 1) (by norm_num),
    eventually_mathieuModeRatio_center hν] with q hq h0
  norm_num only [Int.reduceAdd, Int.reduceSub] at hq
  dsimp only [Z]
  rw [hq, h0]
  ring

/-- The resolvent after retaining its constant and linear terms in the eigenvalue shift. -/
private theorem mathieuModeResolvent_sub_linear_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) {m : ℤ} (hm : m ≠ 0) :
    let u := (mathieuModeGap ν m)⁻¹
    (fun q => mathieuModeResolvent ν m q - (u - mathieuEigenvalueShift ν q * u ^ 2))
      =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
  intro u
  let Δ := mathieuEigenvalueShift ν
  let Z := mathieuModeResolvent ν m
  have hΔ : Δ =O[𝓝 0] (fun q : ℂ => q ^ 2) := mathieuLambda_sub_sq_isBigO_zero hν
  have hΔ₂ : (fun q => Δ q ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
    simpa only [← pow_mul] using hΔ.pow 2
  have hh := isBigO_mul_pow_at_zero (hΔ₂.const_mul_left (u ^ 2))
    (mathieuModeResolvent_isBigO_zero hν hm)
  obtain ⟨B, hB, hgap⟩ := eventually_norm_mathieuNoncentralDenominator hν
  refine hh.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [hgap] with q hq
  have hA := norm_pos_iff.mp (hB.trans_le (hq m hm))
  have hD : mathieuModeGap ν m ≠ 0 := sq_sub_add_two_mul_sq_ne_zero hν hm
  dsimp only [Z, u, Δ, mathieuEigenvalueShift, mathieuModeResolvent]
  field_simp [hA, hD]
  dsimp only [mathieuModeGap]
  ring

/-- The quadratic resolvent approximation has a sixth-order remainder in the coupling. -/
private theorem mathieuModeResolvent_sub_quadratic_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) {m : ℤ} (hm : m ≠ 0) :
    let u := (mathieuModeGap ν m)⁻¹
    (fun q => mathieuModeResolvent ν m q -
      (u - mathieuEigenvalueShift ν q * u ^ 2 + mathieuEigenvalueShift ν q ^ 2 * u ^ 3))
      =O[𝓝 0] (fun q : ℂ => q ^ 6) := by
  intro u
  let Δ := mathieuEigenvalueShift ν
  let Z := mathieuModeResolvent ν m
  have hΔ : Δ =O[𝓝 0] (fun q : ℂ => q ^ 2) := mathieuLambda_sub_sq_isBigO_zero hν
  have hΔ₃ : (fun q => Δ q ^ 3) =O[𝓝 0] (fun q : ℂ => q ^ 6) := by
    simpa only [← pow_mul] using hΔ.pow 3
  have hh := isBigO_mul_pow_at_zero (hΔ₃.const_mul_left (-(u ^ 3)))
    (mathieuModeResolvent_isBigO_zero hν hm)
  obtain ⟨B, hB, hgap⟩ := eventually_norm_mathieuNoncentralDenominator hν
  refine hh.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [hgap] with q hq
  have hA := norm_pos_iff.mp (hB.trans_le (hq m hm))
  have hD : mathieuModeGap ν m ≠ 0 := sq_sub_add_two_mul_sq_ne_zero hν hm
  dsimp only [Z, u, Δ, mathieuEigenvalueShift, mathieuModeResolvent]
  field_simp [hA, hD]
  dsimp only [mathieuModeGap]
  ring

/-- If one factor is bounded and both have constant approximations of the same order, their
product has the product approximation to that order. -/
private theorem isBigO_mul_sub_const {f g : ℂ → ℂ} {a b : ℂ} {n : ℕ}
    (hf : f =O[𝓝 0] (fun q : ℂ => q ^ (0 : ℕ)))
    (ha : (fun q => f q - a) =O[𝓝 0] (fun q : ℂ => q ^ n))
    (hb : (fun q => g q - b) =O[𝓝 0] (fun q : ℂ => q ^ n)) :
    (fun q => f q * g q - a * b) =O[𝓝 0] (fun q : ℂ => q ^ n) := by
  have hh : (fun q => f q * (g q - b)) =O[𝓝 0] (fun q : ℂ => q ^ n) := by
    simpa only [zero_add] using isBigO_mul_pow_at_zero hf hb
  exact (hh.add (ha.const_mul_left b)).congr_left fun q => by ring

/-- The order-four combination of resolvents, expanded to first order in the shift. -/
private theorem mathieuModeResolvent_product_sub_linear_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    let Z := mathieuModeResolvent ν
    let u := (mathieuModeGap ν 1)⁻¹
    let v := (mathieuModeGap ν 2)⁻¹
    (fun q => (Z 1 q) ^ 2 * Z 2 q -
      (u ^ 2 * v - mathieuEigenvalueShift ν q * (2 * u ^ 3 * v + u ^ 2 * v ^ 2)))
      =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
  intro Z u v
  let Δ := mathieuEigenvalueShift ν
  let e (q : ℂ) := Z 1 q - u
  let f (q : ℂ) := Z 2 q - v
  have he : e =O[𝓝 0] (fun q : ℂ => q ^ 2) :=
    mathieuModeResolvent_sub_inv_isBigO_zero hν (m := 1) (by norm_num)
  have hf : f =O[𝓝 0] (fun q : ℂ => q ^ 2) :=
    mathieuModeResolvent_sub_inv_isBigO_zero hν (m := 2) (by norm_num)
  have he' : (fun q => e q + Δ q * u ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 4) :=
    (mathieuModeResolvent_sub_linear_isBigO_zero hν (m := 1) (by norm_num)).congr_left
      fun q => by dsimp only [e, Z, Δ, u]; ring
  have hf' : (fun q => f q + Δ q * v ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 4) :=
    (mathieuModeResolvent_sub_linear_isBigO_zero hν (m := 2) (by norm_num)).congr_left
      fun q => by dsimp only [f, Z, Δ, v]; ring
  have he₂ : (fun q => e q ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
    simpa only [← pow_mul] using he.pow 2
  have hz : (fun q => e q ^ 2 * Z 2 q) =O[𝓝 0] (fun q : ℂ => q ^ 4) :=
    isBigO_mul_pow_at_zero he₂ (mathieuModeResolvent_isBigO_zero hν (m := 2) (by norm_num))
  have hef := (isBigO_mul_pow_at_zero he hf).const_mul_left (2 * u)
  exact ((hz.add hef).add ((he'.const_mul_left (2 * u * v)).add
    (hf'.const_mul_left (u ^ 2)))).congr_left fun q => by
      dsimp only [e, f, Δ]
      ring

/-- The order-six combination needs only the zero-coupling resolvent values. -/
private theorem mathieuModeResolvent_product_sub_const_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    let Z := mathieuModeResolvent ν
    let u := (mathieuModeGap ν 1)⁻¹
    let v := (mathieuModeGap ν 2)⁻¹
    let w := (mathieuModeGap ν 3)⁻¹
    (fun q => (Z 1 q) ^ 2 * (Z 2 q) ^ 2 * (Z 1 q + Z 3 q) - u ^ 2 * v ^ 2 * (u + w))
      =O[𝓝 0] (fun q : ℂ => q ^ 2) := by
  intro Z u v w
  have hZ (j : ℤ) (hj : j ≠ 0) : Z j =O[𝓝 0] (fun q : ℂ => q ^ (0 : ℕ)) :=
    mathieuModeResolvent_isBigO_zero hν hj
  have hA (j : ℤ) (hj : j ≠ 0) :
      (fun q => Z j q - (mathieuModeGap ν j)⁻¹) =O[𝓝 0] (fun q : ℂ => q ^ 2) :=
    mathieuModeResolvent_sub_inv_isBigO_zero hν hj
  have hP (j : ℤ) (hj : j ≠ 0) :
      (fun q => Z j q ^ 2 - ((mathieuModeGap ν j)⁻¹) ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 2) := by
    simpa only [sq] using isBigO_mul_sub_const (hZ j hj) (hA j hj) (hA j hj)
  have hZsq (j : ℤ) (hj : j ≠ 0) : (fun q => Z j q ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ (0 : ℕ)) := by
    simpa only [← pow_mul, Nat.zero_mul] using (hZ j hj).pow 2
  have hB : (fun q => Z 1 q ^ 2 * Z 2 q ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ (0 : ℕ)) :=
    isBigO_mul_pow_at_zero (hZsq 1 (by norm_num)) (hZsq 2 (by norm_num))
  have hD : (fun q => Z 1 q ^ 2 * Z 2 q ^ 2 - u ^ 2 * v ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 2) :=
    isBigO_mul_sub_const (hZsq 1 (by norm_num)) (hP 1 (by norm_num)) (hP 2 (by norm_num))
  have hS : (fun q => Z 1 q + Z 3 q - (u + w)) =O[𝓝 0] (fun q : ℂ => q ^ 2) :=
    ((hA 1 (by norm_num)).add (hA 3 (by norm_num))).congr_left fun q => by
      dsimp only [u, w]
      ring
  exact isBigO_mul_sub_const hB hD hS

/-- The positive-side term of the central equation in powers of the coupling and the shift. -/
private def mathieuPositiveModeExpansion (ν q : ℂ) : ℂ :=
  let u := (mathieuModeGap ν 1)⁻¹
  let v := (mathieuModeGap ν 2)⁻¹
  let w := (mathieuModeGap ν 3)⁻¹
  let Δ := mathieuEigenvalueShift ν q
  q ^ 2 * (u - Δ * u ^ 2 + Δ ^ 2 * u ^ 3) +
    q ^ 4 * (u ^ 2 * v - Δ * (2 * u ^ 3 * v + u ^ 2 * v ^ 2)) +
    q ^ 6 * (u ^ 2 * v ^ 2 * (u + w))

/-- The adjacent positive mode contributes the prescribed terms through order six. -/
private theorem mathieuModeRatio_one_sub_expansion_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    (fun q : ℂ => q * mathieuModeRatio ν 1 q - mathieuPositiveModeExpansion ν q)
      =O[𝓝 0] (fun q : ℂ => q ^ 8) := by
  have hp (n : ℕ) : (fun q : ℂ => q ^ n) =O[𝓝 0] (fun q : ℂ => q ^ n) := isBigO_refl _ _
  have hA := isBigO_mul_pow_at_zero (hp 2)
    (mathieuModeResolvent_sub_quadratic_isBigO_zero hν (m := 1) (by norm_num))
  have hB := isBigO_mul_pow_at_zero (hp 4) (mathieuModeResolvent_product_sub_linear_isBigO_zero hν)
  have hC := isBigO_mul_pow_at_zero (hp 6) (mathieuModeResolvent_product_sub_const_isBigO_zero hν)
  exact (((mathieuModeRatio_one_sub_resolvent_isBigO_zero hν).add hA).add (hB.add hC)).congr_left
    fun q => by dsimp only [mathieuPositiveModeExpansion]; ring

/-- The sum of both nearest-mode resolvent powers at zero coupling. -/
private def mathieuResolventPowerSum (ν : ℂ) (n : ℕ) : ℂ :=
  ((mathieuModeGap ν 1)⁻¹) ^ n + ((mathieuModeGap (-ν) 1)⁻¹) ^ n

/-- The zero-shift coefficient of the two-mode resolvent product. -/
private def mathieuResolventTwoModeProduct (ν : ℂ) : ℂ :=
  let u (a : ℂ) := (mathieuModeGap a 1)⁻¹
  let v (a : ℂ) := (mathieuModeGap a 2)⁻¹
  u ν ^ 2 * v ν + u (-ν) ^ 2 * v (-ν)

/-- The linear coefficient in the shift of the two-mode resolvent product. -/
private def mathieuResolventTwoModeLinearTerm (ν : ℂ) : ℂ :=
  let u (a : ℂ) := (mathieuModeGap a 1)⁻¹
  let v (a : ℂ) := (mathieuModeGap a 2)⁻¹
  (-(2 * u ν ^ 3 * v ν + u ν ^ 2 * v ν ^ 2)) -
    (2 * u (-ν) ^ 3 * v (-ν) + u (-ν) ^ 2 * v (-ν) ^ 2)

/-- The zero-shift coefficient involving the first three modes. -/
private def mathieuResolventThreeModeProduct (ν : ℂ) : ℂ :=
  let u (a : ℂ) := (mathieuModeGap a 1)⁻¹
  let v (a : ℂ) := (mathieuModeGap a 2)⁻¹
  let w (a : ℂ) := (mathieuModeGap a 3)⁻¹
  u ν ^ 2 * v ν ^ 2 * (u ν + w ν) + u (-ν) ^ 2 * v (-ν) ^ 2 * (u (-ν) + w (-ν))

/-- The implicit polynomial obtained from expanding both sides of the central recurrence. -/
private def mathieuShiftImplicitPolynomial (A B C E F G : ℂ) (D : ℂ → ℂ) (q : ℂ) : ℂ :=
  A * q ^ 2 - B * q ^ 2 * D q + C * q ^ 2 * (D q) ^ 2 +
    E * q ^ 4 + F * q ^ 4 * D q + G * q ^ 6

/-- The central recurrence is approximated by the implicit polynomial through degree six. -/
private theorem mathieuEigenvalueShift_sub_implicit_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    let D := mathieuEigenvalueShift ν
    (fun q => D q - mathieuShiftImplicitPolynomial
      (mathieuResolventPowerSum ν 1) (mathieuResolventPowerSum ν 2) (mathieuResolventPowerSum ν 3)
      (mathieuResolventTwoModeProduct ν) (mathieuResolventTwoModeLinearTerm ν)
      (mathieuResolventThreeModeProduct ν) D q) =O[𝓝 0] (fun q : ℂ => q ^ 8) := by
  intro D
  have hp := mathieuModeRatio_one_sub_expansion_isBigO_zero hν
  have hm := mathieuModeRatio_one_sub_expansion_isBigO_zero (nonintegerOrder_neg hν)
  refine (hp.add hm).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_mathieuNormalSegment_zero hν, eventually_mathieuModeRatio_center hν]
    with q hq h0
  have hrec : D q = q * (mathieuModeRatio ν 1 q + mathieuModeRatio ν (-1) q) := by
    have hh := mathieuModeRatio_recurrence hν hq 0
    simpa only [D, mathieuEigenvalueShift, Int.cast_zero, mul_zero, add_zero, zero_add, zero_sub,
      h0, mul_one] using hh
  simp only [mathieuModeRatio_neg_order hν, mathieuShiftImplicitPolynomial,
    mathieuPositiveModeExpansion, mathieuEigenvalueShift_neg_order hν, mathieuResolventPowerSum,
    mathieuResolventTwoModeProduct, mathieuResolventTwoModeLinearTerm,
    mathieuResolventThreeModeProduct, pow_one]
  dsimp only [D] at hrec ⊢
  linear_combination -hrec

/-- The first two substitutions in an implicit expansion give remainders of orders four and six. -/
private theorem mathieuImplicitShift_remainders {D : ℂ → ℂ} {A B C E F G : ℂ}
    (hD : D =O[𝓝 0] (fun q : ℂ => q ^ 2))
    (h : (fun q => D q - mathieuShiftImplicitPolynomial A B C E F G D q)
      =O[𝓝 0] (fun q : ℂ => q ^ 8)) :
    ((fun q => D q - A * q ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 4)) ∧
      (fun q => D q - (A * q ^ 2 + (E - B * A) * q ^ 4))
        =O[𝓝 0] (fun q : ℂ => q ^ 6) := by
  have hpow (z : ℂ) (n : ℕ) :
      (fun q : ℂ => z * q ^ n) =O[𝓝 0] (fun q : ℂ => q ^ n) :=
    isBigO_const_mul_self z _ _
  have hD₂ : (fun q => D q ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
    simpa only [← pow_mul] using hD.pow 2
  have hC := isBigO_mul_pow_at_zero (m := 2) (n := 4) (hpow C 2) hD₂
  have hF := isBigO_mul_pow_at_zero (m := 4) (n := 2) (hpow F 4) hD
  have htail : (fun q => C * q ^ 2 * (D q) ^ 2 + F * q ^ 4 * D q + G * q ^ 6)
      =O[𝓝 0] (fun q : ℂ => q ^ 6) :=
    (hC.add hF).add (hpow G 6)
  have hB := isBigO_mul_pow_at_zero (hpow (-B) 2) hD
  have h₄ : (fun q => D q - A * q ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 4) := by
    have ht := ((h.trans (isBigO_pow_at_zero_of_le (by norm_num : 4 ≤ 8))).add hB).add
      ((hpow E 4).add (htail.trans (isBigO_pow_at_zero_of_le (by norm_num : 4 ≤ 6))))
    exact ht.congr_left fun q => by dsimp only [mathieuShiftImplicitPolynomial]; ring
  refine ⟨h₄, ?_⟩
  have hs := ((h.trans (isBigO_pow_at_zero_of_le (by norm_num : 6 ≤ 8))).add
    (isBigO_mul_pow_at_zero (hpow (-B) 2) h₄)).add htail
  exact hs.congr_left fun q => by dsimp only [mathieuShiftImplicitPolynomial]; ring

/-- Solving the implicit equation to order six gives a remainder of order eight. -/
private theorem explicit_mathieuShift_of_implicit {D : ℂ → ℂ} {A B C E F G : ℂ}
    (hD : D =O[𝓝 0] (fun q : ℂ => q ^ 2))
    (h : (fun q => D q - mathieuShiftImplicitPolynomial A B C E F G D q)
      =O[𝓝 0] (fun q : ℂ => q ^ 8)) :
    (fun q => D q - (A * q ^ 2 + (E - B * A) * q ^ 4 +
      (G + F * A - B * (E - B * A) + C * A ^ 2) * q ^ 6))
      =O[𝓝 0] (fun q : ℂ => q ^ 8) := by
  obtain ⟨h₄, h₆⟩ := mathieuImplicitShift_remainders hD h
  have hpow (z : ℂ) (n : ℕ) :
      (fun q : ℂ => z * q ^ n) =O[𝓝 0] (fun q : ℂ => q ^ n) :=
    isBigO_const_mul_self z _ _
  have hs := hD.add (hpow A 2)
  have hA := isBigO_mul_pow_at_zero (hpow (-B) 2) h₆
  have hB := isBigO_mul_pow_at_zero (hpow C 2) (isBigO_mul_pow_at_zero h₄ hs)
  have hC := isBigO_mul_pow_at_zero (hpow F 4) h₄
  exact (((h.add hA).add hB).add hC).congr_left fun q => by
    dsimp only [mathieuShiftImplicitPolynomial]
    ring

/-- The degree-four coefficient after eliminating the shift from the implicit polynomial. -/
private def mathieuShiftQuarticCoeff (ν : ℂ) : ℂ :=
  mathieuResolventTwoModeProduct ν - mathieuResolventPowerSum ν 2 * mathieuResolventPowerSum ν 1

/-- The degree-six coefficient after eliminating the shift from the implicit polynomial. -/
private def mathieuShiftSexticCoeff (ν : ℂ) : ℂ :=
  mathieuResolventThreeModeProduct ν +
    mathieuResolventTwoModeLinearTerm ν * mathieuResolventPowerSum ν 1 -
    mathieuResolventPowerSum ν 2 * mathieuShiftQuarticCoeff ν +
    mathieuResolventPowerSum ν 3 * (mathieuResolventPowerSum ν 1) ^ 2

/-- The explicit expansion whose coefficients are still written as resolvent combinations. -/
private theorem mathieuEigenvalueShift_sub_explicit_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    (fun q => mathieuEigenvalueShift ν q -
      (mathieuResolventPowerSum ν 1 * q ^ 2 + mathieuShiftQuarticCoeff ν * q ^ 4 +
        mathieuShiftSexticCoeff ν * q ^ 6)) =O[𝓝 0] (fun q : ℂ => q ^ 8) :=
  explicit_mathieuShift_of_implicit (mathieuLambda_sub_sq_isBigO_zero hν)
    (mathieuEigenvalueShift_sub_implicit_isBigO_zero hν)

/-- The linear factors of the unperturbed denominators do not vanish at noninteger order. -/
private theorem mathieuOrder_add_nat_ne_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (n : ℕ) : ν + (n : ℂ) ≠ 0 := by
  intro h
  apply hν (-(n : ℤ))
  push_cast
  linear_combination -h

/-- The quadratic factors in the DLMF expressions exclude only integer orders. -/
private theorem mathieuOrder_sq_sub_nat_sq_ne_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (n : ℕ) : ν ^ 2 - (n : ℂ) ^ 2 ≠ 0 := by
  rw [show ν ^ 2 - (n : ℂ) ^ 2 = (ν + n) * (ν - n) by ring]
  exact mul_ne_zero (mathieuOrder_add_nat_ne_zero hν n) (sub_ne_zero.mpr (by
    exact (hν (n : ℤ)).symm))

/-- Evaluate the first resolvent power sum. -/
private theorem mathieuResolventPowerSum_one_eq {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    mathieuResolventPowerSum ν 1 = 1 / (2 * (ν ^ 2 - 1)) := by
  have h₁ : ν + 1 ≠ 0 := by simpa using mathieuOrder_add_nat_ne_zero hν 1
  have h₁' : -ν + 1 ≠ 0 := by
    simpa using mathieuOrder_add_nat_ne_zero (nonintegerOrder_neg hν) 1
  have hS : ν ^ 2 - 1 ≠ 0 := by simpa using mathieuOrder_sq_sub_nat_sq_ne_zero hν 1
  norm_num [mathieuResolventPowerSum, mathieuModeGap_eq]
  field_simp [h₁, h₁', hS]
  ring

/-- Explicit quartic coefficient of the Mathieu eigenvalue shift. -/
private theorem mathieuShiftQuarticCoeff_eq {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    mathieuShiftQuarticCoeff ν =
      (5 * ν ^ 2 + 7) / (32 * (ν ^ 2 - 1) ^ 3 * (ν ^ 2 - 4)) := by
  have h₁ : ν + 1 ≠ 0 := by simpa using mathieuOrder_add_nat_ne_zero hν 1
  have h₁' : -ν + 1 ≠ 0 := by
    simpa using mathieuOrder_add_nat_ne_zero (nonintegerOrder_neg hν) 1
  have h₂ : ν + 2 ≠ 0 := by simpa using mathieuOrder_add_nat_ne_zero hν 2
  have h₂' : -ν + 2 ≠ 0 := by
    simpa using mathieuOrder_add_nat_ne_zero (nonintegerOrder_neg hν) 2
  have hS₁ : ν ^ 2 - 1 ≠ 0 := by simpa using mathieuOrder_sq_sub_nat_sq_ne_zero hν 1
  have hS₂ : ν ^ 2 - 4 ≠ 0 := by
    have h := mathieuOrder_sq_sub_nat_sq_ne_zero hν 2
    norm_num at h
    exact h
  rw [mathieuShiftQuarticCoeff, mathieuResolventPowerSum_one_eq hν]
  norm_num [mathieuResolventTwoModeProduct, mathieuResolventPowerSum, mathieuModeGap_eq]
  field_simp [h₁, h₁', h₂, h₂', hS₁, hS₂]
  ring

/-- Explicit sextic coefficient of the Mathieu eigenvalue shift. -/
private theorem mathieuShiftSexticCoeff_eq {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    mathieuShiftSexticCoeff ν = (9 * ν ^ 4 + 58 * ν ^ 2 + 29) /
      (64 * (ν ^ 2 - 1) ^ 5 * (ν ^ 2 - 4) * (ν ^ 2 - 9)) := by
  have h₁ : ν + 1 ≠ 0 := by simpa using mathieuOrder_add_nat_ne_zero hν 1
  have h₁' : -ν + 1 ≠ 0 := by
    simpa using mathieuOrder_add_nat_ne_zero (nonintegerOrder_neg hν) 1
  have h₂ : ν + 2 ≠ 0 := by simpa using mathieuOrder_add_nat_ne_zero hν 2
  have h₂' : -ν + 2 ≠ 0 := by
    simpa using mathieuOrder_add_nat_ne_zero (nonintegerOrder_neg hν) 2
  have h₃ : ν + 3 ≠ 0 := by simpa using mathieuOrder_add_nat_ne_zero hν 3
  have h₃' : -ν + 3 ≠ 0 := by
    simpa using mathieuOrder_add_nat_ne_zero (nonintegerOrder_neg hν) 3
  have hS₁ : ν ^ 2 - 1 ≠ 0 := by simpa using mathieuOrder_sq_sub_nat_sq_ne_zero hν 1
  have hS₂ : ν ^ 2 - 4 ≠ 0 := by
    have h := mathieuOrder_sq_sub_nat_sq_ne_zero hν 2
    norm_num at h
    exact h
  have hS₃ : ν ^ 2 - 9 ≠ 0 := by
    have h := mathieuOrder_sq_sub_nat_sq_ne_zero hν 3
    norm_num at h
    exact h
  rw [mathieuShiftSexticCoeff, mathieuResolventPowerSum_one_eq hν, mathieuShiftQuarticCoeff_eq hν]
  norm_num [mathieuResolventThreeModeProduct, mathieuResolventTwoModeLinearTerm,
    mathieuResolventPowerSum, mathieuModeGap_eq]
  field_simp [h₁, h₁', h₂, h₂', h₃, h₃', hS₁, hS₂, hS₃]
  ring

end DLMF.Mathieu
