/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Spheroidal.Angular.ExpansionSupport
import all DLMF.Spheroidal.Spectrum.GreenDerivative
import DLMF.Legendre.Harmonics
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.PSeries

/-!
# Equiconvergence of the spheroidal and Ferrers projections

The mixed Green identity bounds the coordinates across the finite spectral cutoff
using the gaps of the unperturbed spectrum and Bessel's inequality. The diagonal
spherical-harmonic addition formula bounds each normalized Ferrers mode on the
closed interval. Summing the cross-cut bounds gives a uniform estimate for the
difference of the two projections (DLMF §30.4(iv)).
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology InnerProductSpace

namespace DLMF.Spheroidal

/-- Spectral data required for comparing the spheroidal and Ferrers projections. -/
private structure AngularProjectionData (m : ℕ) where
  /-- The normalized spheroidal modes form a Hilbert basis for each coupling. -/
  basis : ℝ → HilbertBasis ℕ ℝ AngularL2
  /-- The Hilbert basis uses the Ferrers-normalized representatives. -/
  basis_apply : ∀ t j, basis t j = angularMode m t j
  /-- The spectrum at zero coupling is quadratic in the degree. -/
  eigenvalue_zero : ∀ j : ℕ, spheroidalEigenvalue (m + j) m 0 =
    ((m + j : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) + 1)
  /-- Green's formula for one mode at each of the two couplings. -/
  cross_green : ∀ j k : ℕ, ∀ t : ℝ,
    (spheroidalEigenvalue (m + j) m 0 - spheroidalEigenvalue (m + k) m t) *
        ⟪angularMode m 0 j, angularMode m t k⟫_ℝ =
      t * ⟪angularMode m 0 j, angularPotentialMul (angularMode m t k)⟫_ℝ
  /-- The zero-coupling modes use the continuous Ferrers endpoint values. -/
  mode_zero : ∀ j : ℕ, ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 →
    spheroidalPs (m + j) m x 0 = (DLMF.Legendre.ferrersPNat (m + j) m x).re

/-- Each basis gives orthonormality of the corresponding normalized modes. -/
private lemma AngularProjectionData.orthonormal {m : ℕ} (data : AngularProjectionData m)
    (t : ℝ) : Orthonormal ℝ (angularMode m t) := by
  have H : ⇑(data.basis t) = angularMode m t := funext (data.basis_apply t)
  rw [← H]
  exact (data.basis t).orthonormal

/-- The orthogonal projection onto the first angular modes. -/
private def angularProjection (m N : ℕ) (t : ℝ) (f : AngularL2) : AngularL2 :=
  ∑ k ∈ Finset.range N, ⟪angularMode m t k, f⟫_ℝ • angularMode m t k

/-- Angular projections converge to the input in the Hilbert space. -/
private lemma tendsto_angularProjection {m : ℕ}
    (data : AngularProjectionData m) (t : ℝ) (f : AngularL2) :
    Tendsto (fun N => angularProjection m N t f) atTop (𝓝 f) := by
  let B := data.basis t
  have H := (B.hasSum_repr f).tendsto_sum_nat
  simpa only [angularProjection, HilbertBasis.repr_apply_apply, data.basis_apply, B] using H

/-- The projection retains an angular coordinate exactly when its index is below the cutoff. -/
private lemma inner_angularProjection {m : ℕ}
    (data : AngularProjectionData m) (N j : ℕ) (t : ℝ) (f : AngularL2) :
    ⟪angularMode m t j, angularProjection m N t f⟫_ℝ =
      if j < N then ⟪angularMode m t j, f⟫_ℝ else 0 := by
  classical
  have H := orthonormal_iff_ite.mp (data.orthonormal t)
  unfold angularProjection
  simp only [inner_sum, real_inner_smul_right, H, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

/-- Multiplication by the real angular potential is self-adjoint. -/
private lemma angularPotentialMul_inner_comm (f g : AngularL2) :
    ⟪f, angularPotentialMul g⟫_ℝ = ⟪angularPotentialMul f, g⟫_ℝ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_angularPotentialMul f, ae_angularPotentialMul g] with x hf hg
  rw [hf, hg, Real.inner_apply, Real.inner_apply]
  ring

/-- The distance of the index from the opposite side of the spectral cutoff. -/
private def angularCutDistance (N j : ℕ) : ℕ := if j < N then N - j else j + 1 - N

/-- The larger of the cutoff and the shifted mode index. -/
private def angularCutScale (N j : ℕ) : ℕ := max N (j + 1)

/-- The distance across the cutoff is positive on each side. -/
private lemma angularCutDistance_pos (N j : ℕ) : 0 < angularCutDistance N j := by
  unfold angularCutDistance
  split_ifs <;> omega

/-- The cross-cut distance is no larger than the characteristic scale. -/
private lemma angularCutDistance_le_scale (N j : ℕ) :
    angularCutDistance N j ≤ angularCutScale N j := by
  unfold angularCutDistance angularCutScale
  split_ifs
  · exact (Nat.sub_le _ _).trans (le_max_left _ _)
  · exact (Nat.sub_le _ _).trans (le_max_right _ _)

/-- The scale used in the gap estimate is positive. -/
private lemma angularCutScale_pos (N j : ℕ) : 0 < angularCutScale N j :=
  (Nat.succ_pos j).trans_le (le_max_right _ _)

/-- Across the cutoff, the unperturbed eigenvalue gap is bounded below by the distance times
the scale. -/
private lemma angularCut_gap_zero {m : ℕ}
    (data : AngularProjectionData m) (N j k : ℕ) (hside : j < N ∧ N ≤ k ∨ k < N ∧ N ≤ j) :
    (angularCutDistance N j : ℝ) * (angularCutScale N j : ℝ) ≤
      |spheroidalEigenvalue (m + j) m 0 - spheroidalEigenvalue (m + k) m 0| := by
  have he : spheroidalEigenvalue (m + j) m 0 - spheroidalEigenvalue (m + k) m 0 =
      ((j : ℝ) - k) * ((j : ℝ) + k + 2 * m + 1) := by
    rw [data.eigenvalue_zero j, data.eigenvalue_zero k]
    push_cast
    ring
  have hscale : (angularCutScale N j : ℝ) ≤ (j : ℝ) + k + 2 * m + 1 := by
    rw [angularCutScale, Nat.cast_max, max_le_iff]
    constructor
    · have hN : (N : ℝ) ≤ max (j : ℝ) k := by
        exact_mod_cast (show N ≤ max j k from hside.elim
          (fun h => h.2.trans (le_max_right _ _)) (fun h => h.2.trans (le_max_left _ _)))
      have hj := Nat.cast_nonneg (α := ℝ) j
      have hk := Nat.cast_nonneg (α := ℝ) k
      have hm := Nat.cast_nonneg (α := ℝ) m
      exact hN.trans (max_le (by linarith only [hk,hm]) (by linarith only [hj,hm]))
    · push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have hscale0 := (Nat.cast_nonneg (α := ℝ) (angularCutScale N j)).trans hscale
  have hd : (angularCutDistance N j : ℝ) ≤ |(j : ℝ) - k| := by
    rcases hside with ⟨hj, hk⟩ | ⟨hk, hj⟩
    · rw [angularCutDistance, ite_eq_left hj, Nat.cast_sub hj.le]
      have h := Nat.cast_le (α := ℝ).2 hk
      linarith only [h, neg_le_abs ((j : ℝ) - k)]
    · rw [angularCutDistance, ite_eq_right hj.not_gt, Nat.cast_sub (by omega : N ≤ j + 1)]
      have h := Nat.cast_le (α := ℝ).2 (show k + 1 ≤ N by omega)
      push_cast at h ⊢
      linarith only [h, le_abs_self ((j : ℝ) - k)]
  rw [he, abs_mul, abs_of_nonneg hscale0]
  exact mul_le_mul hd hscale (Nat.cast_nonneg _) (abs_nonneg _)

/-- At sufficiently large cutoff, the perturbed cross-cut gap retains half the unperturbed
bound. -/
private lemma angularCut_gap {m : ℕ}
    (data : AngularProjectionData m) (N j k : ℕ) (t : ℝ) (ht : 2 * |t| ≤ (N : ℝ))
    (hside : j < N ∧ N ≤ k ∨ k < N ∧ N ≤ j) :
    (angularCutDistance N j : ℝ) * (angularCutScale N j : ℝ) / 2 ≤
      |spheroidalEigenvalue (m + j) m 0 - spheroidalEigenvalue (m + k) m t| := by
  let d := (angularCutDistance N j : ℝ) * (angularCutScale N j : ℝ)
  let a := spheroidalEigenvalue (m + j) m 0
  let b := spheroidalEigenvalue (m + k) m 0
  let c := spheroidalEigenvalue (m + k) m t
  have hd1 : (1 : ℝ) ≤ (angularCutDistance N j : ℝ) := by
    exact_mod_cast (angularCutDistance_pos N j)
  have hle : (N : ℝ) ≤ d := by
    exact (Nat.cast_le.mpr (le_max_left N (j + 1))).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hd1)
  have htri := abs_sub_le a c b
  have hz : d ≤ |a - b| := angularCut_gap_zero data N j k hside
  have hp : |c - b| ≤ |t| := abs_spheroidalEigenvalue_sub_zero_le (Nat.le_add_right m k) t
  change d / 2 ≤ |a - c|
  linarith only [htri, hle, hz, hp, ht]

/-- The mixed Green identity bounds each overlap across the cutoff. -/
private lemma abs_inner_angularMode_cut_le {m : ℕ}
    (data : AngularProjectionData m) (N j k : ℕ) (t : ℝ) (ht : 2 * |t| ≤ (N : ℝ))
    (hside : j < N ∧ N ≤ k ∨ k < N ∧ N ≤ j) :
    |⟪angularMode m 0 j, angularMode m t k⟫_ℝ| ≤
      (2 * |t| / ((angularCutDistance N j : ℝ) * (angularCutScale N j : ℝ))) *
        |⟪angularMode m t k, angularPotentialMul (angularMode m 0 j)⟫_ℝ| := by
  let d := (angularCutDistance N j : ℝ) * (angularCutScale N j : ℝ)
  have hd : 0 < d := mul_pos (Nat.cast_pos.2 (angularCutDistance_pos N j))
    (Nat.cast_pos.2 (angularCutScale_pos N j))
  have hg := congrArg abs (data.cross_green j k t)
  rw [abs_mul, abs_mul, angularPotentialMul_inner_comm,
    real_inner_comm (angularMode m t k) (angularPotentialMul (angularMode m 0 j))] at hg
  have hgap := angularCut_gap data N j k t ht hside
  have hv := (mul_le_mul_of_nonneg_right hgap (abs_nonneg _)).trans_eq hg
  change |⟪angularMode m 0 j, angularMode m t k⟫_ℝ| ≤
    (2 * |t| / d) * |⟪angularMode m t k, angularPotentialMul (angularMode m 0 j)⟫_ℝ|
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linear_combination 2 * hv

/-- Bessel's inequality bounds the projection across the cutoff in one Ferrers coordinate. -/
private lemma abs_inner_angularMode_sum_cut_le {m : ℕ}
    (data : AngularProjectionData m) (N j : ℕ) (t : ℝ) (ht : 2 * |t| ≤ (N : ℝ))
    (f : AngularL2) (s : Finset ℕ) (hside : ∀ k ∈ s, j < N ∧ N ≤ k ∨ k < N ∧ N ≤ j) :
    |⟪angularMode m 0 j, ∑ k ∈ s, ⟪angularMode m t k, f⟫_ℝ • angularMode m t k⟫_ℝ| ≤
      2 * |t| * ‖f‖ / ((angularCutDistance N j : ℝ) * (angularCutScale N j : ℝ)) := by
  let r := 2 * |t| / ((angularCutDistance N j : ℝ) * (angularCutScale N j : ℝ))
  let v := angularPotentialMul (angularMode m 0 j)
  let a (k : ℕ) := |⟪angularMode m t k, f⟫_ℝ|
  let b (k : ℕ) := |⟪angularMode m t k, v⟫_ℝ|
  have ho := data.orthonormal t
  have hnorm : ‖v‖ ≤ 1 := (norm_angularPotentialMul_le _).trans_eq
    ((data.orthonormal 0).1 j)
  have hA : Real.sqrt (∑ k ∈ s, a k ^ 2) ≤ ‖f‖ := by
    have H := Real.sqrt_le_sqrt (ho.sum_inner_products_le f (s := s))
    simpa only [Real.sqrt_sq (norm_nonneg f), Real.norm_eq_abs, a] using H
  have hB : Real.sqrt (∑ k ∈ s, b k ^ 2) ≤ ‖v‖ := by
    have H := Real.sqrt_le_sqrt (ho.sum_inner_products_le v (s := s))
    simpa only [Real.sqrt_sq (norm_nonneg v), Real.norm_eq_abs, b] using H
  have hc : ∑ k ∈ s, a k * b k ≤ ‖f‖ := by
    simpa only [mul_one] using (Real.sum_mul_le_sqrt_mul_sqrt s a b).trans
      (mul_le_mul hA (hB.trans hnorm) (Real.sqrt_nonneg _) (norm_nonneg _))
  simp only [inner_sum, real_inner_smul_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ ∑ k ∈ s, r * (a k * b k) := Finset.sum_le_sum fun k hk => by
      rw [mul_left_comm r (a k)]
      exact mul_le_mul_of_nonneg_left (abs_inner_angularMode_cut_le data N j k t ht (hside k hk))
        (abs_nonneg _)
    _ = r * ∑ k ∈ s, a k * b k := (Finset.mul_sum _ _ _).symm
    _ ≤ r * ‖f‖ := mul_le_mul_of_nonneg_left hc (by dsimp only [r]; positivity)
    _ = _ := by dsimp only [r]; ring

/-- Every coordinate of the projection difference satisfies the cross-cut gap bound. -/
private lemma abs_inner_sub_angularProjection_cut_le {m : ℕ}
    (data : AngularProjectionData m) (N j : ℕ) (t : ℝ)
    (ht : 2 * |t| ≤ (N : ℝ)) (f : AngularL2) :
    |⟪angularMode m 0 j, angularProjection m N t f - angularProjection m N 0 f⟫_ℝ| ≤
      2 * |t| * ‖f‖ / ((angularCutDistance N j : ℝ) * (angularCutScale N j : ℝ)) := by
  by_cases hj : j < N
  · have H : Tendsto (fun M => |⟪angularMode m 0 j,
        angularProjection m M t f - angularProjection m N t f⟫_ℝ|) atTop
        (𝓝 |⟪angularMode m 0 j, f - angularProjection m N t f⟫_ℝ|) :=
      (tendsto_const_nhds.inner ((tendsto_angularProjection data t f).sub_const
        (angularProjection m N t f))).abs
    have H' := le_of_tendsto H (by
      filter_upwards [eventually_ge_atTop N] with M hM
      unfold angularProjection
      rw [← Finset.sum_Ico_eq_sub _ hM]
      exact abs_inner_angularMode_sum_cut_le data N j t ht f _ (fun k hk =>
        Or.inl ⟨hj, (Finset.mem_Ico.mp hk).1⟩))
    rw [inner_sub_right, inner_angularProjection data, ite_eq_left hj, ← neg_sub, abs_neg]
    simpa only [inner_sub_right] using H'
  · rw [inner_sub_right, inner_angularProjection data, ite_eq_right hj, sub_zero, angularProjection]
    exact abs_inner_angularMode_sum_cut_le data N j t ht f _ (fun k hk =>
      Or.inr ⟨Finset.mem_range.mp hk, le_of_not_gt hj⟩)

/-- The summable power of the distance from the cutoff in the pointwise bound. -/
private def angularDistanceWeight (N j : ℕ) : ℝ :=
  (angularCutDistance N j : ℝ) ^ (-5 / 4 : ℝ)

/-- Each positive distance from the cutoff occurs at most twice. -/
private lemma sum_angularDistanceWeight_le (N : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, angularDistanceWeight N j ≤
      2 * ∑' k : ℕ, (k : ℝ) ^ (-5 / 4 : ℝ) := by
  classical
  let f (k : ℕ) := (k : ℝ) ^ (-5 / 4 : ℝ)
  let a := s.filter (· < N)
  let b := s.filter (fun j => ¬ j < N)
  have hs : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have ha : ∑ j ∈ a, angularDistanceWeight N j ≤ ∑' k, f k := by
    have hI : Set.InjOn (fun j : ℕ => N - j) a := by
      intro i hi j hj h
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only at h
      omega
    calc
      _ = ∑ k ∈ a.image (fun j => N - j), f k := by
        rw [Finset.sum_image hI]
        exact Finset.sum_congr rfl fun j hj => by
          simp only [angularDistanceWeight, angularCutDistance,
            ite_eq_left (Finset.mem_filter.mp hj).2, f]
      _ ≤ _ := hs.sum_le_tsum _ (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hb : ∑ j ∈ b, angularDistanceWeight N j ≤ ∑' k, f k := by
    have hI : Set.InjOn (fun j : ℕ => j + 1 - N) b := by
      intro i hi j hj h
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only at h
      omega
    calc
      _ = ∑ k ∈ b.image (fun j => j + 1 - N), f k := by
        rw [Finset.sum_image hI]
        exact Finset.sum_congr rfl fun j hj => by
          simp only [angularDistanceWeight, angularCutDistance,
            ite_eq_right (Finset.mem_filter.mp hj).2, f]
      _ ≤ _ := hs.sum_le_tsum _ (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _)
  rw [← Finset.sum_filter_add_sum_filter_not s (· < N)]
  exact (add_le_add ha hb).trans_eq (by simp only [f, two_mul])

/-- The mode size divided by the spectral gap has a summable distance factor. -/
private lemma sqrt_index_div_angularCut_le {N : ℕ} (hN : 0 < N) (j : ℕ) :
    Real.sqrt ((j : ℝ) + 1) / ((angularCutDistance N j : ℝ) * (angularCutScale N j : ℝ)) ≤
      (N : ℝ) ^ (-1 / 4 : ℝ) * angularDistanceWeight N j := by
  let d := (angularCutDistance N j : ℝ)
  let s := (angularCutScale N j : ℝ)
  let n := (N : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 (angularCutDistance_pos N j)
  have hs : 0 < s := Nat.cast_pos.2 (angularCutScale_pos N j)
  have hn : 0 < n := Nat.cast_pos.2 hN
  have hj : (j : ℝ) + 1 ≤ s := by
    dsimp only [s, angularCutScale]
    exact_mod_cast (le_max_right N (j + 1))
  have hd' : d ≤ s := Nat.cast_le.mpr (angularCutDistance_le_scale N j)
  have hn' : n ≤ s := Nat.cast_le.mpr (le_max_left _ _)
  have hq : n ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) ≤ Real.sqrt s := by
    refine (mul_le_mul (Real.rpow_le_rpow hn.le hn' (by norm_num))
      (Real.rpow_le_rpow hd.le hd' (by norm_num)) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hs, Real.sqrt_eq_rpow]
    norm_num
  calc
    _ ≤ Real.sqrt s / (d * s) :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hj) (by positivity)
    _ = 1 / (d * Real.sqrt s) := by
      field_simp [hd.ne', hs.ne', (Real.sqrt_pos.2 hs).ne']
      rw [Real.sq_sqrt hs.le]
    _ ≤ 1 / (d * (n ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ))) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hq hd.le)
    _ = _ := by
      rw [show d * (n ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ)) =
        n ^ (1 / 4 : ℝ) * (d ^ (1 : ℝ) * d ^ (1 / 4 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hd, one_div, mul_inv]
      change _ = n ^ (-1 / 4 : ℝ) * d ^ (-5 / 4 : ℝ)
      rw [← Real.rpow_neg hn.le, ← Real.rpow_neg hd.le]
      norm_num


/-- The continuous representative of a normalized angular mode. -/
private def angularModeValue (m j : ℕ) (t x : ℝ) : ℝ :=
  (Real.sqrt (angularModeNormSq m j))⁻¹ * spheroidalPs (m + j) m x t

/-- The continuous representative of the finite angular projection. -/
private def angularProjectionValue (m N : ℕ) (t : ℝ) (f : AngularL2) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, ⟪angularMode m t j, f⟫_ℝ * angularModeValue m j t x

/-- A finite sum of normalized angular modes is continuous. -/
private lemma continuous_angularProjectionValue (m N : ℕ) (t : ℝ) (f : AngularL2) :
    Continuous (angularProjectionValue m N t f) := by
  unfold angularProjectionValue
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul
    (continuous_const.mul (continuous_angularSpheroidalMode m j t)))

/-- The pointwise angular projection represents the Hilbert-space projection. -/
private lemma ae_angularProjectionValue (m N : ℕ) (t : ℝ) (f : AngularL2) :
    ⇑(angularProjection m N t f) =ᵐ[angularMeasure] angularProjectionValue m N t f := by
  let c (j : ℕ) := ⟪angularMode m t j, f⟫_ℝ
  let P (j : ℕ) := c j • angularMode m t j
  have he (j : ℕ) : ⇑(P j) =ᵐ[angularMeasure] fun x => c j * angularModeValue m j t x := by
    filter_upwards [Lp.coeFn_smul (c j) (angularMode m t j), ae_angularMode m t j] with x hx hy
    simp only [P, hx, Pi.smul_apply, smul_eq_mul, hy, angularModeValue]
  filter_upwards [Lp.coeFn_finsetSum (Finset.range N) P,
    (Finset.range N).eventually_all.2 fun j _ => he j] with x hx he'
  change (∑ j ∈ Finset.range N, P j) x = _
  rw [hx, angularProjectionValue, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj => he' j hj

/-- Diagonal spherical addition bounds the normalized Ferrers mode on the closed interval. -/
private lemma abs_angularModeValue_zero_le {m : ℕ}
    (data : AngularProjectionData m) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |angularModeValue m j 0 x| ≤ Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) := by
  have H := DLMF.Legendre.factorial_ratio_mul_sq_ferrersPNat_re_le_one
    (Nat.le_add_right m j) hx
  have hle : |angularModeValue m j 0 x| ≤ Real.sqrt (((m + j : ℕ) : ℝ) + 1 / 2) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (by positivity), angularModeValue, data.mode_zero j x hx,
      mul_pow, inv_pow, Real.sq_sqrt (angularModeNormSq_pos m j).le,
      angularModeNormSq_inv, mul_assoc]
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (mul_one _)
  refine hle.trans ?_
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ) + 1)]
  refine Real.sqrt_le_sqrt ?_
  push_cast
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) j)]

/-- The uniform error bound for the difference of the two projections. -/
private def angularProjectionBound (m N : ℕ) (t : ℝ) (f : AngularL2) : ℝ :=
  ((2 * |t| * ‖f‖) * Real.sqrt ((m : ℝ) + 1)) *
    (2 * ∑' k : ℕ, (k : ℝ) ^ (-5 / 4 : ℝ)) * (N : ℝ) ^ (-1 / 4 : ℝ)

/-- All finite Ferrers projections of the difference obey the same pointwise bound. -/
private lemma abs_angularProjectionValue_projection_sub_zero_le {m : ℕ}
    (data : AngularProjectionData m) (N M : ℕ) (hN : 0 < N) (t : ℝ)
    (ht : 2 * |t| ≤ (N : ℝ)) (f : AngularL2) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |angularProjectionValue m M 0 (angularProjection m N t f - angularProjection m N 0 f) x| ≤
      angularProjectionBound m N t f := by
  let c := 2 * |t| * ‖f‖ * Real.sqrt ((m : ℝ) + 1)
  let r := (N : ℝ) ^ (-1 / 4 : ℝ)
  let rate (j : ℕ) := (angularCutDistance N j : ℝ) * (angularCutScale N j : ℝ)
  have hrate (j : ℕ) : 0 < rate j := mul_pos
    (Nat.cast_pos.2 (angularCutDistance_pos N j)) (Nat.cast_pos.2 (angularCutScale_pos N j))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold angularProjectionValue
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range M, (c * r) * angularDistanceWeight N j := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ (2 * |t| * ‖f‖ / rate j) *
            (Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) :=
          mul_le_mul (abs_inner_sub_angularProjection_cut_le data N j t ht f)
            (abs_angularModeValue_zero_le data j hx) (abs_nonneg _)
            (div_nonneg (by positivity) (hrate j).le)
        _ = c * (Real.sqrt ((j : ℝ) + 1) / rate j) := by dsimp only [c]; ring
        _ ≤ c * (r * angularDistanceWeight N j) :=
          mul_le_mul_of_nonneg_left (sqrt_index_div_angularCut_le hN j) hc
        _ = _ := by ring
    _ ≤ (c * r) * (2 * ∑' k : ℕ, (k : ℝ) ^ (-5 / 4 : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_angularDistanceWeight_le N _) (mul_nonneg hc hr)
    _ = _ := by simp only [angularProjectionBound, c, r]; ring

/-- The bound survives the Hilbert-space limit and extends to the closed angular interval. -/
private lemma abs_angularProjectionValue_sub_zero_le {m : ℕ}
    (data : AngularProjectionData m) (N : ℕ) (hN : 0 < N) (t : ℝ)
    (ht : 2 * |t| ≤ (N : ℝ)) (f : AngularL2) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |angularProjectionValue m N t f x - angularProjectionValue m N 0 f x| ≤
      angularProjectionBound m N t f := by
  let e := angularProjection m N t f - angularProjection m N 0 f
  let g (x : ℝ) := angularProjectionValue m N t f x - angularProjectionValue m N 0 f x
  let C := angularProjectionBound m N t f
  let constant (y : ℝ) : AngularL2 :=
    (memLp_const (μ := angularMeasure) (p := 2) y).toLp (fun _ => y)
  have hc (y : ℝ) : ⇑(constant y) =ᵐ[angularMeasure] (fun _ => y) :=
    (memLp_const (μ := angularMeasure) (p := 2) y).coeFn_toLp
  have he : ⇑e =ᵐ[angularMeasure] g := by
    filter_upwards [Lp.coeFn_sub (angularProjection m N t f) (angularProjection m N 0 f),
      ae_angularProjectionValue m N t f, ae_angularProjectionValue m N 0 f] with x hx h1 h2
    simpa only [e, g, Pi.sub_apply, h1, h2] using hx
  have hbound (M : ℕ) : ∀ᵐ x ∂angularMeasure, |(angularProjection m M 0 e) x| ≤ C := by
    filter_upwards [ae_angularProjectionValue m M 0 e,
      ae_restrict_mem measurableSet_Ioo (μ := volume)] with x heq hx
    rw [heq]
    exact abs_angularProjectionValue_projection_sub_zero_le data N M hN t ht f
      (Ioo_subset_Icc_self hx)
  have hlimit := tendsto_angularProjection data 0 e
  have hUpper : e ≤ constant C := by
    apply le_of_tendsto' hlimit
    intro M
    apply (Lp.coeFn_le _ _).1
    filter_upwards [hbound M, hc C] with x hb hx
    rw [hx]
    exact (abs_le.mp hb).2
  have hLower : constant (-C) ≤ e := by
    apply ge_of_tendsto' hlimit
    intro M
    apply (Lp.coeFn_le _ _).1
    filter_upwards [hbound M, hc (-C)] with x hb hx
    rw [hx]
    exact (abs_le.mp hb).1
  have hAE : (fun x => min (|g x|) C) =ᵐ[angularMeasure] fun x => |g x| := by
    filter_upwards [(Lp.coeFn_le _ _).2 hUpper, (Lp.coeFn_le _ _).2 hLower, he, hc C, hc (-C)]
      with x hU hL hx hC hC'
    rw [hx, hC] at hU
    rw [hx, hC'] at hL
    exact min_eq_left (abs_le.mpr ⟨hL,hU⟩)
  have hCont : Continuous (fun x => |g x|) :=
    ((continuous_angularProjectionValue m N t f).sub
      (continuous_angularProjectionValue m N 0 f)).abs
  have hMin := hCont.min (continuous_const (y := C))
  have hEq := Measure.eqOn_open_of_ae_eq hAE isOpen_Ioo hMin.continuousOn hCont.continuousOn
  have hx' := hEq.of_subset_closure hMin.continuousOn hCont.continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]) hx
  calc
    |g x| = min (|g x|) C := hx'.symm
    _ ≤ C := min_le_right _ _

/-- The uniform projection bound tends to zero as the cutoff grows. -/
private lemma tendsto_angularProjectionBound_zero (m : ℕ) (t : ℝ) (f : AngularL2) :
    Tendsto (fun N => angularProjectionBound m N t f) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp
    tendsto_natCast_atTop_atTop
  simpa only [angularProjectionBound, mul_zero, Function.comp_apply, neg_div] using
    h.const_mul (((2 * |t| * ‖f‖) * Real.sqrt ((m : ℝ) + 1)) *
      (2 * ∑' k : ℕ, (k : ℝ) ^ (-5 / 4 : ℝ)))

/-- The projections are equiconvergent on the closed angular interval. -/
private lemma tendstoUniformlyOn_angularProjectionValue_sub_zero {m : ℕ}
    (data : AngularProjectionData m)
    (t : ℝ) (f : AngularL2) :
    TendstoUniformlyOn (fun N x => angularProjectionValue m N t f x -
      angularProjectionValue m N 0 f x) (fun _ => 0) atTop (Icc (-1 : ℝ) 1) := by
  refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε => ?_)
  have hsmall := (tendsto_angularProjectionBound_zero m t f).eventually (gt_mem_nhds hε)
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * |t| ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hsmall, hlarge, eventually_gt_atTop (0 : ℕ)] with N hN hrate hNpos x hx
  simp only [dist_zero_left, Real.norm_eq_abs]
  exact (abs_angularProjectionValue_sub_zero_le data N hNpos t hrate f hx).trans_lt hN

/-- The normalized projection agrees with the prescribed spheroidal partial sum. -/
private lemma angularProjectionValue_eq (m N : ℕ) (t : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 angularMeasure) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    angularProjectionValue m N t (hf.toLp f) x =
      ∑ j ∈ Finset.range N,
        spheroidalExpansionCoeff m t f (m + j) * spheroidalPs (m + j) m x t := by
  let g (x : ℝ) := ∑ j ∈ Finset.range N,
    spheroidalExpansionCoeff m t f (m + j) * spheroidalPs (m + j) m x t
  let P (j : ℕ) := ⟪angularMode m t j, hf.toLp f⟫_ℝ • angularMode m t j
  have he : ⇑(angularProjection m N t (hf.toLp f)) =ᵐ[angularMeasure] g := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.range N) P,
      (Finset.range N).eventually_all.2 fun j _ => ae_angularMode_projection m j t hf] with x h hP
    change (∑ j ∈ Finset.range N, P j) x = _
    rw [h, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj => hP j hj
  have he' := (ae_angularProjectionValue m N t (hf.toLp f)).symm.trans he
  have hc : Continuous g := continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (continuous_angularSpheroidalMode m j t))
  have hL := continuous_angularProjectionValue m N t (hf.toLp f)
  have hEq := Measure.eqOn_open_of_ae_eq he' isOpen_Ioo hL.continuousOn hc.continuousOn
  exact hEq.of_subset_closure hL.continuousOn hc.continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]) hx

/-- The projection estimates establish the spheroidal–Ferrers equiconvergence of DLMF
§30.4(iv). -/
private theorem tendstoUniformlyOn_spheroidalExpansion_sub_ferrers_from_projection {m : ℕ}
    (data : AngularProjectionData m)
    (γ2 : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    TendstoUniformlyOn (fun (N : ℕ) (x : ℝ) =>
        ∑ n ∈ Finset.Icc m N, spheroidalExpansionCoeff m γ2 f n * spheroidalPs n m x γ2 -
          ∑ n ∈ Finset.Icc m N, ((n : ℝ) + 1 / 2) * (((n - m).factorial : ℝ) / (n + m).factorial) *
            (∫ t in (-1 : ℝ)..1, f t * (DLMF.Legendre.ferrersPNat n m t).re) *
            (DLMF.Legendre.ferrersPNat n m x).re)
      (fun _ => 0) atTop (Icc (-1 : ℝ) 1) := by
  let s (N : ℕ) := N + 1 - m
  have hs : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [eventually_ge_atTop (K + m)] with N hN
    dsimp only [s]; omega
  have hConvergence := tendstoUniformlyOn_angularProjectionValue_sub_zero data γ2 (hf.toLp f)
  have hU := hConvergence.seq_tendstoUniformlyOn s hs
  let e : ℕ ↪ ℕ := ⟨fun j => m + j, fun _ _ h => Nat.add_left_cancel h⟩
  have hRange (N : ℕ) : Finset.Icc m N = (Finset.range (s N)).map e := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    change (m ≤ n ∧ n ≤ N) ↔ ∃ j, j < N + 1 - m ∧ m + j = n
    constructor
    · rintro ⟨hm, hn⟩
      exact ⟨n - m, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  refine hU.congr (Eventually.of_forall fun N x hx => ?_)
  simp only [hRange, Finset.sum_map, angularProjectionValue_eq _ _ _ hf hx]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [e, spheroidalExpansionCoeff_def,
    data.mode_zero j x hx]
  congr 2
  exact intervalIntegral.integral_congr (fun t ht => by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [data.mode_zero j t ht]
    rfl)

end DLMF.Spheroidal
