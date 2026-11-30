/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.UniformLG
import DLMFMathlib.Analysis.ODE.LiouvilleGreenReal
import DLMFMathlib.Analysis.ODE.LiouvilleGreenVolterra
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Uniform estimates for parabolic cylinder functions with negative parameter

This file proves a general recessive Liouville–Green expansion with explicit error bounds and
applies it to Temme's form DLMF 12.10.31 of the uniform expansion of `U(-μ²/2, μt√2)`.

## Main definitions

* `CylinderUniformExpansion.truncSeries`: a truncated series `∑_{s<N} a_s(t)/u^s`.
* `CylinderUniformExpansion.recipSqrt`: `p(t) = (t² - 1)^{-1/2}`.
* `CylinderUniformExpansion.temmeCoeff`, `CylinderUniformExpansion.temmeCoeffDeriv`,
  `CylinderUniformExpansion.temmeCoeffDeriv2`: Temme's coefficients `φ_s(τ(t))` and their first and
  second derivatives.

## Main results

* `CylinderUniformExpansion.core`: the general recessive Liouville–Green core.
* `CylinderUniformExpansion.temme_recursion`: Temme's coefficients satisfy the Liouville–Green
  recursion.
* `parabolicCylinderU_temme_uniform`: Temme's form of the uniform expansion (DLMF 12.10.31).

## Implementation notes

`CylinderUniformExpansion.core` applies to any amplitude `A` with `ξ' = A⁻²` on `(b, ∞)`, any
coefficient family satisfying the Liouville–Green recursion with uniform bounds and limits at `+∞`,
and any solution `U` of `U'' = μ⁴A⁻⁴U` normalized at `+∞`; the expansions of `U` and of `U'` then
hold with explicit constants. Temme's coefficients satisfy the recursion by the polynomial
recursion DLMF 12.10.33 and tend to `0` at `t = ∞` for `s ≥ 1`, so that the normalizer is
exactly `h(μ)`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Confluent

open Polynomial

/-- A truncated series `∑_{s<N} a_s(t)/u^s`. -/
@[expose]
noncomputable def CylinderUniformExpansion.truncSeries (a : ℕ → ℝ → ℝ) (N : ℕ)
    (u t : ℝ) : ℝ := ∑ s ∈
    Finset.range N, a s t / u^s

/-- The Liouville–Green series with coefficients `(-1)^s a_s` is
`CylinderUniformExpansion.truncSeries`. -/
lemma CylinderUniformExpansion.lgSeries_eq (a : ℕ → ℝ → ℝ) (N : ℕ) (u t : ℝ) :
    LiouvilleGreen.lgSeries u (fun s t => (-1)^s * a s t) N t =
        CylinderUniformExpansion.truncSeries a N u t := by
  unfold LiouvilleGreen.lgSeries CylinderUniformExpansion.truncSeries
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, ← mul_pow]; norm_num

/-- The Liouville–Green series with parameter `-u` is `CylinderUniformExpansion.truncSeries`. -/
lemma CylinderUniformExpansion.lgSeries_neg_eq (a : ℕ → ℝ → ℝ) (N : ℕ) (u t : ℝ) :
    LiouvilleGreen.lgSeries (-u) a N t = CylinderUniformExpansion.truncSeries a N u t := by
  unfold LiouvilleGreen.lgSeries CylinderUniformExpansion.truncSeries
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [neg_pow u s, mul_comm ((-1:ℝ)^s) (u^s), ← div_div, mul_div_assoc, mul_div_assoc,
    ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero s (by norm_num : (-1:ℝ) ≠ 0))]

/-- A truncated series with leading term `1` and bounded coefficients is within `K/u` of `1`. -/
lemma CylinderUniformExpansion.abs_sum_sub_one_le {N : ℕ} (hN : 1 ≤ N) {f : ℕ → ℝ}
    (hf0 : f 0 = 1) {K : ℕ → ℝ}
    (hK : ∀ s < N, |f s| ≤ K s) {u : ℝ} (hu : 1 ≤ u) :
    |∑ s ∈ Finset.range N, f s / u^s - 1| ≤ (∑ s ∈ Finset.range N, K s) / u := by
  have h := CylinderLiouvilleGreen.abs_sum_sub_one_le hN (f := fun s => if s < N then f s else 0)
    (K := fun s => if s < N then K s else 0) (by simp [hf0, show 0 < N by omega])
    (fun s => by split_ifs with hs; exacts [hK s hs, by simp]) hu
  have e1 : ∑ s ∈ Finset.range N, (if s < N then f s else 0) / u^s =
      ∑ s ∈ Finset.range N, f s / u^s :=
    Finset.sum_congr rfl fun s hs => by simp [Finset.mem_range.1 hs]
  have e2 : ∑ s ∈ Finset.range N, (if s < N then K s else 0) = ∑ s ∈ Finset.range N, K s :=
    Finset.sum_congr rfl fun s hs => by simp [Finset.mem_range.1 hs]
  rwa [e1, e2] at h

/-- Termwise derivative of a truncated series. -/
lemma CylinderUniformExpansion.hasDerivAt_truncSeries {b : ℝ} {a ad : ℕ → ℝ → ℝ} {N : ℕ}
    (ha : ∀ s < N, ∀ t, b < t → HasDerivAt (a s) (ad s t) t) (u : ℝ) {t : ℝ} (ht : b < t) :
    HasDerivAt (fun t => CylinderUniformExpansion.truncSeries a N u t)
        (CylinderUniformExpansion.truncSeries ad N u t) t := by
  unfold CylinderUniformExpansion.truncSeries
  exact HasDerivAt.fun_sum fun s hs => (ha s (Finset.mem_range.1 hs) t ht).div_const _

/-- Error bounds of the Liouville–Green expansion from the bounds of its error-control
integrals: `|ε| ≤ J e^{V₀/2}/u^N ≤ C/u^N` and `|A² ε'| ≤ 2C/u^{N-1}`. -/
private lemma CylinderUniformExpansion.abs_le_of_lg_bound {u V0 Vt J I C e e2 : ℝ} {N : ℕ}
    (h4 : |e| ≤ J / u ^ N * Real.exp (Vt / (2 * u)))
    (h5 : |e2| ≤ 2 * u * (J / u ^ N) * Real.exp (Vt / (2 * u))) (hN : 1 ≤ N) (hu1 : 1 ≤ u)
    (hVt0 : 0 ≤ Vt) (hVt : Vt ≤ V0) (hJ0 : 0 ≤ J) (hJ : J ≤ I) (hC : I * Real.exp (V0/2) ≤ C) :
    |e| ≤ J * Real.exp (V0/2) / u ^ N ∧ |e| ≤ C / u ^ N ∧ |e2| ≤ 2 * C / u ^ (N-1) := by
  have e1 : Real.exp (Vt / (2*u)) ≤ Real.exp (V0/2) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1 : J * Real.exp (V0/2) ≤ C :=
    (mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le).trans hC
  have hp : 0 < u ^ N := by positivity
  have hpow : u ^ N = u ^ (N-1) * u := by rw [← pow_succ, Nat.sub_add_cancel hN]
  have e4 : |e| ≤ J * Real.exp (V0/2) / u ^ N := by
    calc |e| ≤ J / u ^ N * Real.exp (Vt / (2 * u)) := h4
      _ ≤ J / u ^ N * Real.exp (V0/2) := by gcongr
      _ = _ := by ring
  refine ⟨e4, e4.trans (div_le_div_of_nonneg_right h1 hp.le), ?_⟩
  calc |e2| ≤ 2 * u * (J / u ^ N) * Real.exp (Vt / (2 * u)) := h5
    _ ≤ 2 * u * (J / u ^ N) * Real.exp (V0/2) := by gcongr
    _ = 2 * u * (J * Real.exp (V0/2) / u ^ N) := by ring
    _ ≤ 2 * u * (C / u ^ N) := by gcongr
    _ = 2 * C / u ^ (N-1) := by rw [hpow]; field_simp

/-- The Liouville–Green solution with `N` terms of the expansion in the setting of
`CylinderUniformExpansion.core`: `W = A e^{-uξ} (∑_{s<N} a_s/u^s + ε)` solves
`W'' = (u²/A⁴) W` on `(b, ∞)`, with the error bounds of `ε` and `ε → 0`. -/
private lemma CylinderUniformExpansion.core_solution {b : ℝ} {A A1 A2 ξ : ℝ → ℝ}
    (hA : ∀ t, b < t → 0 < A t) (hA1 : ∀ t, b < t → HasDerivAt A (A1 t) t)
    (hA2 : ∀ t, b < t → HasDerivAt A1 (A2 t) t) (hA2c : ContinuousOn A2 (Ioi b))
    (hξ : ∀ t, b < t → HasDerivAt ξ ((A t ^ 2)⁻¹) t)
    (hVi : ∀ c, b < c → IntegrableOn (fun t => |A t * A2 t - (fun _ => (0:ℝ)) t * A t ^ 2|)
      (Ioi c))
    {V0 : ℝ} (hV : ∀ t, b < t → ∫ x in Ioi t, |A x * A2 x - (fun _ => (0:ℝ)) x * A x ^ 2| ≤ V0)
    {N : ℕ} (hN : 1 ≤ N) {a ad ad2 : ℕ → ℝ → ℝ}
    (ha : ∀ s < N, ∀ t, b < t → HasDerivAt (a s) (ad s t) t)
    (had : ∀ s < N, ∀ t, b < t → HasDerivAt (ad s) (ad2 s t) t)
    (had2 : ∀ s < N, ContinuousOn (ad2 s) (Ioi b)) (h0 : ∀ t, b < t → ad 0 t = 0)
    (hrec : ∀ s < N, ∀ t, b < t → A t ^ 2 * ad2 s t + 2 * A t * A1 t * ad s t +
      A t * A2 t * a s t = 2 * ad (s+1) t)
    (hNi : ∀ c, b < c → IntegrableOn (fun t => |ad N t|) (Ioi c))
    {I : ℝ} (hI : ∀ t, b < t → ∫ x in Ioi t, |ad N x| ≤ I)
    {C : ℝ} (hC : I * Real.exp (V0/2) ≤ C) {u : ℝ} (hu1 : 1 ≤ u) :
    ∃ ε ε' w' : ℝ → ℝ, (∀ t, b < t → HasDerivAt ε (ε' t) t ∧
      HasDerivAt (fun y => A y * Real.exp (-(u * ξ y)) *
        (CylinderUniformExpansion.truncSeries a N u y + ε y)) (w' t) t ∧
      HasDerivAt w' (u ^ 2 * (A t ^ 4)⁻¹ * (A t * Real.exp (-(u * ξ t)) *
        (CylinderUniformExpansion.truncSeries a N u t + ε t))) t) ∧
      (∀ t, b < t → |ε t| ≤ C / u ^ N ∧ |A t ^ 2 * ε' t| ≤ 2 * C / u ^ (N-1)) ∧
      Tendsto ε atTop (𝓝 0) := by
  have hu0 : 0 < u := by linarith
  obtain ⟨ε, ε', w', HLG⟩ := LiouvilleGreen.exists_solution_expansion_exp (a := b) hu0
    (A := A) (A' := A1) (A'' := A2) (ξ := ξ) (g := fun _ => 0)
    (fun x hx => (hA x hx).ne') hA1 hA2 hA2c continuousOn_const hξ hVi (n := N)
    (As := fun s t => (-1)^s * a s t) (Ad := fun s t => (-1)^s * ad s t)
    (Ad2 := fun s t => (-1)^s * ad2 s t)
    (fun s hs x hx => (ha s hs x hx).const_mul _)
    (fun s hs x hx => (had s hs x hx).const_mul _)
    (fun s hs => continuousOn_const.mul (had2 s hs))
    (fun x hx => by simp [h0 x hx])
    (fun s hs x hx => by
      have := hrec s hs x hx
      simp only [zero_mul, sub_zero]
      rw [pow_succ]
      linear_combination (-1:ℝ)^s * this)
    (fun c' hc' => by simpa [abs_mul] using hNi c' hc')
  simp only [CylinderUniformExpansion.lgSeries_eq] at HLG
  have hεb : ∀ t, b < t → |ε t| ≤ (∫ x in Ioi t, |ad N x|) * Real.exp (V0/2) / u ^ N ∧
      |ε t| ≤ C / u ^ N ∧ |A t ^ 2 * ε' t| ≤ 2 * C / u ^ (N-1) := by
    intro t ht
    have h4 := (HLG t ht).2.2.2.1
    have h5 := (HLG t ht).2.2.2.2
    have hab : (fun x => |(fun s t => (-1:ℝ)^s * ad s t) N x|) = fun x => |ad N x| := by
      funext x; simp [abs_mul]
    simp only [hab] at h4 h5
    exact CylinderUniformExpansion.abs_le_of_lg_bound h4 h5 hN hu1
      (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _) (hV t ht)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _) (hI t ht) hC
  have hb1 : b < b + 1 := by linarith
  have hεl : Tendsto ε atTop (𝓝 0) := by
    have hb : Tendsto (fun t => (∫ x in Ioi t, |ad N x|) * Real.exp (V0/2) / u^N) atTop (𝓝 0) := by
      simpa using ((LiouvilleGreen.tendsto_integral_Ioi (hNi (b+1) hb1)).mul_const
        (Real.exp (V0/2))).div_const (u^N)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop b] with t ht
    rw [Real.norm_eq_abs]; exact (hεb t ht).1
  exact ⟨ε, ε', w', fun t ht => ⟨(HLG t ht).1, (HLG t ht).2.1,
    by simpa only [add_zero] using (HLG t ht).2.2.1⟩, fun t ht => (hεb t ht).2, hεl⟩

/-- Bounds of the truncated series in `CylinderUniformExpansion.core`: with
`L = ∑_{s<N} l_s/u^s`, `|L - 1| ≤ 1/2` (so `L ≠ 0`) and `|∑_{s<N} a_s/u^s + ε - 1| ≤ 1/2` on
`(b, ∞)` when `|ε| ≤ C/u^N` and `2(∑ K_s + C) ≤ u`. -/
private lemma CylinderUniformExpansion.core_series_bounds {b : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {a : ℕ → ℝ → ℝ} {l : ℕ → ℝ} (ha0 : ∀ t, a 0 t = 1) {K : ℕ → ℝ}
    (hK : ∀ s < N, ∀ t, b < t → |a s t| ≤ K s) (hl : ∀ s < N, Tendsto (a s) atTop (𝓝 (l s)))
    {C u : ℝ} (hC0 : 0 ≤ C) (hu1 : 1 ≤ u) (huK : 2 * ((∑ s ∈ Finset.range N, K s) + C) ≤ u)
    {ε : ℝ → ℝ} (hε : ∀ t, b < t → |ε t| ≤ C / u ^ N) :
    |CylinderUniformExpansion.truncSeries (fun s _ => l s) N u 0 - 1| ≤ 1/2 ∧
      (∀ t, b < t → |CylinderUniformExpansion.truncSeries a N u t + ε t - 1| ≤ 1/2) := by
  have hu0 : 0 < u := by linarith
  set KS := ∑ s ∈ Finset.range N, K s
  have hsmall : (KS + C)/u ≤ 1/2 := by rw [div_le_iff₀ hu0]; linarith
  have hKSu : KS/u ≤ 1/2 := le_trans (div_le_div_of_nonneg_right (by linarith) hu0.le) hsmall
  have hser : ∀ t, b < t → |CylinderUniformExpansion.truncSeries a N u t - 1| ≤ KS/u :=
    fun t ht =>
    CylinderUniformExpansion.abs_sum_sub_one_le hN (ha0 t) (fun s hs => hK s hs t ht) hu1
  have hlK : ∀ s < N, |l s| ≤ K s := fun s hs =>
    le_of_tendsto ((hl s hs).abs) ((eventually_gt_atTop b).mono fun t ht => hK s hs t ht)
  have hl0 : l 0 = 1 := by
    have h := hl 0 hN
    rw [show a 0 = fun _ => 1 from funext ha0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  set L := CylinderUniformExpansion.truncSeries (fun s _ => l s) N u 0
  have hS : |L - 1| ≤ KS/u := CylinderUniformExpansion.abs_sum_sub_one_le hN hl0 hlK hu1
  refine ⟨hS.trans hKSu, fun t ht => ?_⟩
  have hεC1 : |ε t| ≤ C / u := by
    refine (hε t ht).trans (div_le_div_of_nonneg_left hC0 hu0 ?_)
    calc u = u^1 := (pow_one u).symm
      _ ≤ u^N := pow_le_pow_right₀ hu1 hN
  have := hser t ht
  have : |CylinderUniformExpansion.truncSeries a N u t + ε t - 1| ≤
      |CylinderUniformExpansion.truncSeries a N u t - 1| + |ε t| := by
    rw [show CylinderUniformExpansion.truncSeries a N u t + ε t - 1 =
      (CylinderUniformExpansion.truncSeries a N u t - 1) + ε t by ring]
    exact abs_add_le _ _
  have : KS/u + C/u ≤ 1/2 := by rw [← add_div]; exact hsmall
  linarith

/-- `A e^{-uξ} f → 0` at `+∞` when `A → 0`, `ξ` is nondecreasing and `|f - 1| ≤ 1/2` on
`(b, ∞)`. -/
private lemma CylinderUniformExpansion.tendsto_mul_of_abs_sub_one_le {b u : ℝ} {A ξ f : ℝ → ℝ}
    (hA : ∀ t, b < t → 0 < A t) (hξ : ∀ t, b < t → HasDerivAt ξ ((A t ^ 2)⁻¹) t)
    (hAl : Tendsto A atTop (𝓝 0)) (hu0 : 0 < u) (hf : ∀ t, b < t → |f t - 1| ≤ 1/2) :
    Tendsto (fun t => A t * Real.exp (-(u * ξ t)) * f t) atTop (𝓝 0) := by
  have hb1 : b < b + 1 := by linarith
  have hξm : ∀ x t, b < x → x ≤ t → ξ x ≤ ξ t := fun x t hx hxt =>
    LiouvilleGreen.le_of_hasDerivAt_nonneg hξ (fun y _ => inv_nonneg.2 (sq_nonneg _)) hx hxt
  have hb : Tendsto (fun t => (3/2 * Real.exp (-(u * ξ (b+1)))) * A t) atTop (𝓝 0) := by
    simpa using hAl.const_mul (3/2 * Real.exp (-(u * ξ (b+1))))
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [eventually_gt_atTop b] with t ht
    have h12 := abs_le.1 (hf t ht)
    exact (mul_pos (mul_pos (hA t ht) (Real.exp_pos _)) (by linarith [h12.1])).le
  · filter_upwards [eventually_ge_atTop (b+1)] with t ht
    have htb : b < t := by linarith
    have h1 : Real.exp (-(u * ξ t)) ≤ Real.exp (-(u * ξ (b+1))) :=
      Real.exp_le_exp.2 (by nlinarith [hξm (b+1) t hb1 ht])
    have h12 := abs_le.1 (hf t htb)
    have h2 : f t ≤ 3/2 := by linarith [h12.2]
    have hA' := (hA t htb).le
    calc A t * Real.exp (-(u * ξ t)) * f t
        ≤ A t * Real.exp (-(u * ξ (b+1))) * (3/2) := by
          gcongr
          linarith [h12.1]
      _ = 3/2 * Real.exp (-(u * ξ (b+1))) * A t := by ring

/-- Identification of `U` with the Liouville–Green solution
`W = A e^{-uξ} (∑_{s<N} a_s/u^s + ε)`, `u = μ²`, by recessive uniqueness: `U = κ W` on
`(b, ∞)` with `κ ∑_{s<N} l_s/u^s = H`. -/
private lemma CylinderUniformExpansion.core_identification {b μ u : ℝ} (hu : u = μ ^ 2)
    (hu0 : 0 < u) {A ξ : ℝ → ℝ} (hA : ∀ t, b < t → 0 < A t)
    (hξ : ∀ t, b < t → HasDerivAt ξ ((A t ^ 2)⁻¹) t) (hAl : Tendsto A atTop (𝓝 0))
    {N : ℕ} {a : ℕ → ℝ → ℝ} {l : ℕ → ℝ} (hl : ∀ s < N, Tendsto (a s) atTop (𝓝 (l s)))
    {U U' : ℝ → ℂ} {Hμ : ℂ} (hU : ∀ t, b < t → HasDerivAt U (U' t) t)
    (hU' : ∀ t, b < t → HasDerivAt U' (((μ^4 * (A t ^ 4)⁻¹ : ℝ) : ℂ) * U t) t)
    (hUl : Tendsto (fun t => U t / ((A t * Real.exp (-(u * ξ t)) : ℝ) : ℂ)) atTop (𝓝 Hμ))
    {ε w' : ℝ → ℝ}
    (HLG : ∀ t, b < t → HasDerivAt (fun y => A y * Real.exp (-(u * ξ y)) *
        (CylinderUniformExpansion.truncSeries a N u y + ε y)) (w' t) t ∧
      HasDerivAt w' (u ^ 2 * (A t ^ 4)⁻¹ * (A t * Real.exp (-(u * ξ t)) *
        (CylinderUniformExpansion.truncSeries a N u t + ε t))) t)
    (hsum : ∀ t, b < t → |CylinderUniformExpansion.truncSeries a N u t + ε t - 1| ≤ 1/2)
    (hεl : Tendsto ε atTop (𝓝 0))
    (hL0 : CylinderUniformExpansion.truncSeries (fun s _ => l s) N u 0 ≠ 0) :
    ∃ κ : ℂ, (∀ t, b < t → U t = κ * ((A t * Real.exp (-(u * ξ t)) *
      (CylinderUniformExpansion.truncSeries a N u t + ε t) : ℝ) : ℂ)) ∧
      κ * CylinderUniformExpansion.truncSeries (fun s _ => l s) N u 0 = Hμ := by
  have hpos : ∀ t, b < t → 1/2 ≤ CylinderUniformExpansion.truncSeries a N u t + ε t :=
    fun t ht => by
    have := abs_le.1 (hsum t ht); linarith [this.1]
  set L := CylinderUniformExpansion.truncSeries (fun s _ => l s) N u 0 with hLdef
  have hL0' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0
  set W : ℝ → ℝ := fun t => A t * Real.exp (-(u * ξ t)) *
    (CylinderUniformExpansion.truncSeries a N u t + ε t) with hWdef
  set q : ℝ → ℝ := fun t => u^2 * (A t ^ 4)⁻¹ with hq
  have hAe : ∀ t, b < t → 0 < A t * Real.exp (-(u * ξ t)) := fun t ht =>
    mul_pos (hA t ht) (Real.exp_pos _)
  have hWl : Tendsto W atTop (𝓝 0) := CylinderUniformExpansion.tendsto_mul_of_abs_sub_one_le
    (f := fun t => CylinderUniformExpansion.truncSeries a N u t + ε t) hA hξ hAl hu0 hsum
  have hserl : Tendsto (fun t => CylinderUniformExpansion.truncSeries a N u t) atTop (𝓝 L) :=
    tendsto_finsetSum _ fun s hs => (hl s (Finset.mem_range.1 hs)).div_const _
  have hsl : Tendsto (fun t => ((CylinderUniformExpansion.truncSeries a N u t + ε t : ℝ) : ℂ)) atTop
      (𝓝 (L : ℂ)) := by
    have := (hserl.add hεl); rw [add_zero] at this
    exact (Complex.continuous_ofReal.tendsto _).comp this
  have hlim : Tendsto (fun t : ℝ => U t / (W t : ℂ)) atTop (𝓝 (Hμ / L)) := by
    refine (hUl.div hsl hL0').congr' ?_
    filter_upwards [eventually_gt_atTop b] with t ht
    simp only [Pi.div_apply, hWdef]
    push_cast
    rw [div_div]
  obtain ⟨κ, hκ⟩ := CylinderLiouvilleGreen.eq_mul_of_tendsto (b := b) (q := q)
      (U := U) (U' := U')
    (W := W) (W' := w') (fun t ht => hU t ht)
    (fun t ht => (hU' t ht).congr_deriv (by simp only [hq, hu]; push_cast; ring))
    (fun t ht => (HLG t ht).1) (fun t ht => (HLG t ht).2)
    (fun t ht => (mul_pos (hAe t ht) (by linarith [hpos t ht])).ne') hWl hlim
  have hκL : κ * L = Hμ := by
    refine tendsto_nhds_unique ((hsl.const_mul κ).congr' ?_) hUl
    filter_upwards [eventually_gt_atTop b] with t ht
    have hne : ((A t * Real.exp (-(u * ξ t)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (hAe t ht).ne'
    rw [hκ t ht]
    simp only [hWdef]
    push_cast
    have hA0 : (A t : ℂ) ≠ 0 := by exact_mod_cast (hA t ht).ne'
    field_simp
  exact ⟨κ, hκ, hκL⟩

/-- The derivative formula of `CylinderUniformExpansion.core`: if `U = κ W` on `(b, ∞)` for the
Liouville–Green solution `W = A e^{-uξ} (∑_{s<N} a_s/u^s + ε)`, then `U' = κ W'` with `W'`
written out. -/
private lemma CylinderUniformExpansion.core_deriv {b u : ℝ} {A A1 ξ : ℝ → ℝ}
    (hA : ∀ t, b < t → 0 < A t) (hA1 : ∀ t, b < t → HasDerivAt A (A1 t) t)
    (hξ : ∀ t, b < t → HasDerivAt ξ ((A t ^ 2)⁻¹) t) {N : ℕ} {a ad : ℕ → ℝ → ℝ}
    (ha : ∀ s < N, ∀ t, b < t → HasDerivAt (a s) (ad s t) t) {U U' : ℝ → ℂ}
    (hU : ∀ t, b < t → HasDerivAt U (U' t) t) {ε ε' w' : ℝ → ℝ}
    (HLG : ∀ t, b < t → HasDerivAt ε (ε' t) t ∧ HasDerivAt (fun y => A y * Real.exp (-(u * ξ y)) *
        (CylinderUniformExpansion.truncSeries a N u y + ε y)) (w' t) t)
    {κ : ℂ} (hκ : ∀ t, b < t → U t = κ * ((A t * Real.exp (-(u * ξ t)) *
      (CylinderUniformExpansion.truncSeries a N u t + ε t) : ℝ) : ℂ)) {t : ℝ} (ht : b < t) :
    U' t = κ * ((Real.exp (-(u * ξ t)) * ((A1 t - u * (A t)⁻¹) *
      (CylinderUniformExpansion.truncSeries a N u t + ε t) + A t *
        (CylinderUniformExpansion.truncSeries ad N u t + ε' t)) : ℝ) : ℂ) := by
  have hWd : HasDerivAt (fun y => A y * Real.exp (-(u * ξ y)) *
      (CylinderUniformExpansion.truncSeries a N u y + ε y))
      (Real.exp (-(u * ξ t)) * ((A1 t - u * (A t)⁻¹) *
        (CylinderUniformExpansion.truncSeries a N u t + ε t) +
        A t * (CylinderUniformExpansion.truncSeries ad N u t + ε' t))) t := by
    have he := ((hξ t ht).const_mul u).neg.exp
    have hs := (CylinderUniformExpansion.hasDerivAt_truncSeries ha u ht).add (HLG t ht).1
    have := ((hA1 t ht).mul he).mul hs
    convert this using 1
    have hA0 : A t ≠ 0 := (hA t ht).ne'
    simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
    field_simp
    ring
  have hw := (HLG t ht).2.unique hWd
  have hUd : HasDerivAt U (κ * ((w' t : ℝ) : ℂ)) t := by
    refine (((HLG t ht).2.ofReal_comp).const_mul κ).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact hκ y hy
  rw [(hU t ht).unique hUd, hw]

/-- **General recessive core.** Let `A > 0` on `(b, ∞)` with `ξ' = A⁻²`, `A → 0`, and let
coefficients `a_s` satisfy the Liouville–Green recursion
`A² a_s'' + 2AA' a_s' + AA'' a_s = 2 a_{s+1}'` with `a_0 = 1`, uniform bounds on `(b, ∞)` and limits
`l_s` at `+∞`. Let `U` solve `U'' = μ⁴ A⁻⁴ U` with `U/(A e^{-μ²ξ}) → H(μ)`. Then for `μ ≥ μ₀`
(explicitly), with `u = μ²`, `U = (H/L) A e^{-uξ} (∑_{s<N} a_s/u^s + ε)`, `L = ∑_{s<N} l_s/u^s`,
where `|ε| ≤ C u^{-N}` and `|A² ε'| ≤ 2 C u^{1-N}`, together with the corresponding formula for
`U'`. -/
lemma CylinderUniformExpansion.core {b : ℝ} {A A1 A2 ξ : ℝ → ℝ}
    (hA : ∀ t, b < t → 0 < A t) (hA1 : ∀ t, b < t → HasDerivAt A (A1 t) t)
    (hA2 : ∀ t, b < t → HasDerivAt A1 (A2 t) t) (hA2c : ContinuousOn A2 (Ioi b))
    (hξ : ∀ t, b < t → HasDerivAt ξ ((A t ^ 2)⁻¹) t)
    (hVi : ∀ c, b < c → IntegrableOn (fun t => |A t * A2 t - (fun _ => (0:ℝ)) t * A t ^ 2|)
      (Ioi c))
    {V0 : ℝ} (hV : ∀ t, b < t → ∫ x in Ioi t, |A x * A2 x - (fun _ => (0:ℝ)) x * A x ^ 2| ≤ V0)
    (hAl : Tendsto A atTop (𝓝 0))
    {N : ℕ} (hN : 1 ≤ N) {a ad ad2 : ℕ → ℝ → ℝ} {l : ℕ → ℝ}
    (ha : ∀ s < N, ∀ t, b < t → HasDerivAt (a s) (ad s t) t)
    (had : ∀ s < N, ∀ t, b < t → HasDerivAt (ad s) (ad2 s t) t)
    (had2 : ∀ s < N, ContinuousOn (ad2 s) (Ioi b))
    (ha0 : ∀ t, a 0 t = 1) (h0 : ∀ t, b < t → ad 0 t = 0)
    (hrec : ∀ s < N, ∀ t, b < t → A t ^ 2 * ad2 s t + 2 * A t * A1 t * ad s t +
      A t * A2 t * a s t = 2 * ad (s+1) t)
    (hNi : ∀ c, b < c → IntegrableOn (fun t => |ad N t|) (Ioi c))
    {I : ℝ} (hI : ∀ t, b < t → ∫ x in Ioi t, |ad N x| ≤ I)
    {K : ℕ → ℝ} (hK : ∀ s < N, ∀ t, b < t → |a s t| ≤ K s)
    (hl : ∀ s < N, Tendsto (a s) atTop (𝓝 (l s)))
    {U U' : ℝ → ℝ → ℂ} {H : ℝ → ℂ}
    (hU : ∀ μ t, b < t → HasDerivAt (U μ) (U' μ t) t)
    (hU' : ∀ μ t, b < t → HasDerivAt (U' μ) (((μ^4 * (A t ^ 4)⁻¹ : ℝ) : ℂ) * U μ t) t)
    (hUl : ∀ μ, 1 ≤ μ → Tendsto (fun t => U μ t / ((A t * Real.exp (-(μ^2 * ξ t)) : ℝ) : ℂ))
      atTop (𝓝 (H μ)))
    {C μ₀ : ℝ} (hC : I * Real.exp (V0/2) ≤ C) (hμ₀ : 1 ≤ μ₀)
    (hμ₀C : 2 * ((∑ s ∈ Finset.range N, K s) + C) ≤ μ₀^2) :
    ∀ μ, μ₀ ≤ μ →
      |CylinderUniformExpansion.truncSeries (fun s _ => l s) N (μ^2) 0 - 1| ≤ 1/2 ∧
      ∃ ε ε' : ℝ → ℝ, ∀ t, b < t →
        |ε t| ≤ C / (μ^2)^N ∧ |A t ^ 2 * ε' t| ≤ 2 * C / (μ^2)^(N-1) ∧
        U μ t = H μ / (CylinderUniformExpansion.truncSeries (fun s _ => l s) N (μ^2) 0 : ℂ) *
          ((A t * Real.exp (-(μ^2 * ξ t)) *
              (CylinderUniformExpansion.truncSeries a N (μ^2) t + ε t) : ℝ) : ℂ) ∧
        U' μ t = H μ / (CylinderUniformExpansion.truncSeries (fun s _ => l s) N (μ^2) 0 : ℂ) *
          ((Real.exp (-(μ^2 * ξ t)) *
              ((A1 t - μ^2 * (A t)⁻¹) * (CylinderUniformExpansion.truncSeries a N (μ^2) t + ε t) +
            A t * (CylinderUniformExpansion.truncSeries ad N (μ^2) t + ε' t)) : ℝ) : ℂ) := by
  intro μ hμ
  have hμ1 : 1 ≤ μ := hμ₀.trans hμ
  have hμ0 : 0 < μ := by linarith
  have hμμ : μ₀^2 ≤ μ^2 := by nlinarith
  set u := μ^2 with hu
  have hu1 : 1 ≤ u := by nlinarith
  have hu0 : 0 < u := by linarith
  have hb1 : b < b + 1 := by linarith
  have hI0 : 0 ≤ I :=
    (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _).trans (hI _ hb1)
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ I * Real.exp (V0/2)).trans hC
  obtain ⟨ε, ε', w', HLG, hεC, hεl⟩ := CylinderUniformExpansion.core_solution hA hA1 hA2 hA2c
    hξ hVi hV hN ha had had2 h0 hrec hNi hI hC hu1
  obtain ⟨hS, hsum⟩ := CylinderUniformExpansion.core_series_bounds hN ha0 hK hl hC0 hu1
    (hμ₀C.trans hμμ) fun t ht => (hεC t ht).1
  have hL0 : CylinderUniformExpansion.truncSeries (fun s _ => l s) N u 0 ≠ 0 := by
    have := abs_le.1 hS; intro h; rw [h] at this; linarith [this.1]
  have hL0' : (CylinderUniformExpansion.truncSeries (fun s _ => l s) N u 0 : ℂ) ≠ 0 := by
    exact_mod_cast hL0
  obtain ⟨κ, hκ, hκL⟩ := CylinderUniformExpansion.core_identification hu hu0 hA hξ hAl hl
    (hU μ) (hU' μ) (hUl μ hμ1) (fun t ht => (HLG t ht).2) hsum hεl hL0
  have hκ' : κ = H μ / CylinderUniformExpansion.truncSeries (fun s _ => l s) N u 0 := by
    rw [← hκL]; field_simp
  refine ⟨hS, ε, ε', fun t ht => ⟨(hεC t ht).1, (hεC t ht).2, ?_, ?_⟩⟩
  · rw [hκ t ht, hκ']
  · rw [CylinderUniformExpansion.core_deriv hA hA1 hξ ha (hU μ)
    (fun t ht => ⟨(HLG t ht).1, (HLG t ht).2.1⟩) hκ ht, hκ']

/-! ### Temme's form of the expansion (DLMF 12.10.31) -/

/-- `p(t) = (t²-1)^{-1/2}`. -/
@[expose]
noncomputable def CylinderUniformExpansion.recipSqrt (t : ℝ) : ℝ := (t^2-1) ^ (-(1/2):ℝ)

/-- `p(t) > 0` for `t > 1`. -/
lemma CylinderUniformExpansion.recipSqrt_pos {t : ℝ} (ht : 1 < t) : 0 <
    CylinderUniformExpansion.recipSqrt t :=
  Real.rpow_pos_of_pos (by nlinarith) _

/-- Powers of `p` as real powers of `t²-1`. -/
lemma CylinderUniformExpansion.recipSqrt_pow (n : ℕ) {t : ℝ} (ht : 1 < t) :
    CylinderUniformExpansion.recipSqrt t ^ n = (t^2-1) ^ (-(n/2:ℝ)) := by
  have hy : 0 < t^2-1 := by nlinarith
  rw [CylinderUniformExpansion.recipSqrt, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]; ring_nf

/-- `p² (t²-1) = 1`. -/
lemma CylinderUniformExpansion.recipSqrt_sq_mul {t : ℝ} (ht : 1 < t) :
    CylinderUniformExpansion.recipSqrt t ^ 2 * (t^2-1) = 1 := by
  have hy : 0 < t^2-1 := by nlinarith
  rw [CylinderUniformExpansion.recipSqrt_pow 2 ht, show -((2:ℕ)/2:ℝ) = -1 by norm_num,
                                                                               Real.rpow_neg_one]
  field_simp

/-- `τ(t) = (t p(t) - 1)/2` (DLMF 12.10.32). -/
lemma CylinderUniformExpansion.tau_eq {t : ℝ} (ht : 1 < t) : pcfTau t =
    (t * CylinderUniformExpansion.recipSqrt t - 1)/2 := by
  have hy : 0 < t^2-1 := by nlinarith
  rw [pcfTau, CylinderUniformExpansion.recipSqrt, Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]; ring

/-- `p' = -t p³`. -/
lemma CylinderUniformExpansion.hasDerivAt_recipSqrt {t : ℝ} (ht : 1 < t) :
    HasDerivAt CylinderUniformExpansion.recipSqrt
        (-t * CylinderUniformExpansion.recipSqrt t ^ 3) t := by
  have hy : 0 < t^2-1 := by nlinarith
  have h1 : HasDerivAt (fun t : ℝ => t^2-1) (2*t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const 1
  have := h1.rpow_const (p := -(1/2)) (Or.inl hy.ne')
  rw [CylinderUniformExpansion.recipSqrt_pow 3 ht]
  refine this.congr_deriv ?_
  rw [show (-(1/2):ℝ) - 1 = -((3:ℕ)/2:ℝ) by norm_num]; ring

/-- `τ' = -p³/2`. -/
lemma CylinderUniformExpansion.hasDerivAt_tau {t : ℝ} (ht : 1 < t) :
    HasDerivAt pcfTau (-(CylinderUniformExpansion.recipSqrt t ^ 3)/2) t := by
  have h := (((hasDerivAt_id' t).mul
      (CylinderUniformExpansion.hasDerivAt_recipSqrt ht)).sub_const 1).div_const 2
  have hev : pcfTau =ᶠ[𝓝 t] fun x => (x * CylinderUniformExpansion.recipSqrt x - 1)/2 := by
    filter_upwards [Ioi_mem_nhds ht] with x hx; exact CylinderUniformExpansion.tau_eq hx
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  have hr := CylinderUniformExpansion.recipSqrt_sq_mul ht
  linear_combination (-(CylinderUniformExpansion.recipSqrt t)/2) * hr

/-- `A² = p` for `A = (t²-1)^{-1/4}`. -/
lemma CylinderUniformExpansion.amplitude_sq {t : ℝ} (ht : 1 < t) : CylinderLiouvilleGreen.amplitude
    t ^ 2 = CylinderUniformExpansion.recipSqrt t := by
  have hy : 0 < t^2-1 := by nlinarith
  rw [CylinderLiouvilleGreen.amplitude, CylinderUniformExpansion.recipSqrt, ← Real.rpow_natCast,
      ← Real.rpow_mul hy.le]; norm_num

/-- `A A' = -(t/2) p³`. -/
lemma CylinderUniformExpansion.amplitude_mul_amplitudeDeriv {t : ℝ} (ht : 1 < t) :
    CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv t = -(t/2) *
        CylinderUniformExpansion.recipSqrt t ^ 3 := by
  have hy : 0 < t^2-1 := by nlinarith
  rw [CylinderUniformExpansion.recipSqrt_pow 3 ht, CylinderLiouvilleGreen.amplitude,
      CylinderLiouvilleGreen.amplitudeDeriv, mul_left_comm,
    CylinderLiouvilleGreen.rpow_mul hy (c := -((3:ℕ)/2:ℝ)) (by norm_num)]

/-- `A A'' = (3t²+2)/4 · p⁵`. -/
lemma CylinderUniformExpansion.amplitude_mul_amplitudeDeriv2 {t : ℝ} (ht : 1 < t) :
    CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv2 t = (3*t^2+2)/4 *
        CylinderUniformExpansion.recipSqrt t ^ 5 := by
  have hy : 0 < t^2-1 := by nlinarith
  rw [CylinderUniformExpansion.recipSqrt_pow 5 ht, CylinderLiouvilleGreen.amplitude,
      CylinderLiouvilleGreen.amplitudeDeriv2, mul_left_comm,
    CylinderLiouvilleGreen.rpow_mul hy (c := -((5:ℕ)/2:ℝ)) (by norm_num)]

/-- `τ(τ+1) = p²/4`. -/
lemma CylinderUniformExpansion.tau_mul {t : ℝ} (ht : 1 < t) :
    pcfTau t * (pcfTau t + 1) = CylinderUniformExpansion.recipSqrt t ^ 2 / 4 := by
  rw [CylinderUniformExpansion.tau_eq ht];
      linear_combination (CylinderUniformExpansion.recipSqrt_sq_mul ht)/4

/-- `τ(t) ≥ 0` for `t > 1`. -/
lemma CylinderUniformExpansion.tau_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ pcfTau t := by
  have hr := CylinderUniformExpansion.recipSqrt_sq_mul ht
  have hp := CylinderUniformExpansion.recipSqrt_pos ht
  rw [CylinderUniformExpansion.tau_eq ht]
  have h1 : 1 ≤ (t * CylinderUniformExpansion.recipSqrt t)^2 := by nlinarith
  have h2 : 0 < t * CylinderUniformExpansion.recipSqrt t := by positivity
  nlinarith

/-- `τ(t) ≤ p(t)/2` for `t > 1`. -/
lemma CylinderUniformExpansion.tau_le {t : ℝ} (ht : 1 < t) : pcfTau t ≤
    CylinderUniformExpansion.recipSqrt t / 2 := by
  have h1 := CylinderUniformExpansion.tau_mul ht
  have h2 := CylinderUniformExpansion.tau_nonneg ht
  have h3 := CylinderUniformExpansion.recipSqrt_pos ht
  nlinarith

/-- `p` is antitone on `(1, ∞)`. -/
lemma CylinderUniformExpansion.recipSqrt_anti {c t : ℝ} (hc : 1 < c) (ht : c ≤ t) :
    CylinderUniformExpansion.recipSqrt t ≤ CylinderUniformExpansion.recipSqrt c :=
  Real.rpow_le_rpow_of_nonpos (by nlinarith) (by nlinarith) (by norm_num)

/-- `p(t) → 0` as `t → ∞`. -/
lemma CylinderUniformExpansion.tendsto_recipSqrt : Tendsto CylinderUniformExpansion.recipSqrt
    atTop (𝓝 0) := by
  have hy : Tendsto (fun t : ℝ => t^2-1) atTop atTop := by
    have := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).atTop_add
      (tendsto_const_nhds (x := (-1:ℝ)))
    simpa [sub_eq_add_neg] using this
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp hy

/-- `τ(t) → 0` as `t → ∞`. -/
lemma CylinderUniformExpansion.tendsto_tau : Tendsto pcfTau atTop (𝓝 0) := by
  have hb : Tendsto (fun t => CylinderUniformExpansion.recipSqrt t / 2) atTop (𝓝 0) := by
    simpa using CylinderUniformExpansion.tendsto_recipSqrt.div_const 2
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [eventually_gt_atTop 1] with t ht using CylinderUniformExpansion.tau_nonneg ht
  · filter_upwards [eventually_gt_atTop 1] with t ht using CylinderUniformExpansion.tau_le ht

/-- A polynomial is bounded on `[0, M]`. -/
lemma CylinderUniformExpansion.poly_bound (P : Polynomial ℝ) (M : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ Icc 0 M, |P.eval x| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := M)).exists_bound_of_continuousOn
    P.continuous.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun x hx => (hK x hx).trans (le_max_left _ _)⟩

/-- `φ_s(0) = 0` for `s ≥ 1`. -/
lemma CylinderUniformExpansion.temme_eval_zero (s : ℕ) : (pcfTemmePoly (s+1)).eval 0 = 0 := by
  rw [pcfTemmePoly]; simp [eval_zero_pcfPolyPrimitive]

/-- The differentiated Temme recursion (from DLMF 12.10.33). -/
lemma CylinderUniformExpansion.temme_deriv_succ (s : ℕ) (x : ℝ) :
    (derivative (pcfTemmePoly (s+1))).eval x =
    -4*x^2*(x+1)^2*(derivative (derivative (pcfTemmePoly s))).eval x -
      8*x*(x+1)*(2*x+1)*(derivative (pcfTemmePoly s)).eval x -
      1/4*(20*x^2+20*x+3)*(pcfTemmePoly s).eval x := by
  rw [pcfTemmePoly]
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, derivative_pow,
    derivative_add, derivative_one, derivative_pcfPolyPrimitive]
  simp
  ring

/-- Temme's coefficient `φ_s(τ(t))`. -/
@[expose]
noncomputable def CylinderUniformExpansion.temmeCoeff (s : ℕ) (t : ℝ) : ℝ :=
    (pcfTemmePoly s).eval (pcfTau t)
/-- Its derivative. -/
@[expose]
noncomputable def CylinderUniformExpansion.temmeCoeffDeriv (s : ℕ) (t : ℝ) : ℝ :=
  (derivative (pcfTemmePoly s)).eval (pcfTau t) * (-(CylinderUniformExpansion.recipSqrt t ^ 3)/2)
/-- Its second derivative. -/
@[expose]
noncomputable def CylinderUniformExpansion.temmeCoeffDeriv2 (s : ℕ) (t : ℝ) : ℝ :=
  (derivative (derivative (pcfTemmePoly s))).eval (pcfTau t) *
      (CylinderUniformExpansion.recipSqrt t ^ 6/4) +
    (derivative (pcfTemmePoly s)).eval (pcfTau t) *
        (3/2 * t * CylinderUniformExpansion.recipSqrt t ^ 5)

/-- Derivative of `φ_s(τ(t))`. -/
lemma CylinderUniformExpansion.hasDerivAt_temmeCoeff (s : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (CylinderUniformExpansion.temmeCoeff s)
        (CylinderUniformExpansion.temmeCoeffDeriv s t) t :=
  ((pcfTemmePoly s).hasDerivAt (pcfTau t)).comp t (CylinderUniformExpansion.hasDerivAt_tau ht)

/-- Second derivative of `φ_s(τ(t))`. -/
lemma CylinderUniformExpansion.hasDerivAt_temmeCoeffDeriv (s : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (CylinderUniformExpansion.temmeCoeffDeriv s)
        (CylinderUniformExpansion.temmeCoeffDeriv2 s t) t := by
  have h1 := ((derivative (pcfTemmePoly s)).hasDerivAt (pcfTau t)).comp t
    (CylinderUniformExpansion.hasDerivAt_tau ht)
  have h2 := (((CylinderUniformExpansion.hasDerivAt_recipSqrt ht).pow 3).neg).div_const 2
  refine (h1.mul h2).congr_deriv ?_
  simp only [CylinderUniformExpansion.temmeCoeffDeriv2, Function.comp]
  norm_num
  ring

/-- Continuity of the second derivative of `φ_s(τ(t))`. -/
lemma CylinderUniformExpansion.continuousOn_temmeCoeffDeriv2 (s : ℕ) : ContinuousOn
    (CylinderUniformExpansion.temmeCoeffDeriv2 s) (Ioi 1) := by
  intro t ht
  have hp := (CylinderUniformExpansion.hasDerivAt_recipSqrt ht).continuousAt
  have hτ := (CylinderUniformExpansion.hasDerivAt_tau ht).continuousAt
  have hP : ∀ Q : Polynomial ℝ, ContinuousAt (fun x => Q.eval (pcfTau x)) t := fun Q =>
    Q.continuous.continuousAt.comp hτ
  have hl : ContinuousAt (fun x : ℝ => 3/2 * x) t := continuousAt_const.mul continuousAt_id
  exact (((hP _).mul ((hp.pow 6).div_const 4)).add
    ((hP _).mul (hl.mul (hp.pow 5)))).continuousWithinAt

/-- **The Liouville–Green recursion for Temme's coefficients** `φ_s(τ(t))`, with
`A = (t²-1)^{-1/4}`. -/
lemma CylinderUniformExpansion.temme_recursion (s : ℕ) {t : ℝ} (ht : 1 < t) :
    CylinderLiouvilleGreen.amplitude t ^ 2 * CylinderUniformExpansion.temmeCoeffDeriv2 s t + 2 *
        CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv t *
        CylinderUniformExpansion.temmeCoeffDeriv s t +
      CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv2 t *
          CylinderUniformExpansion.temmeCoeff s t = 2 *
          CylinderUniformExpansion.temmeCoeffDeriv (s+1) t := by
  have e1 := CylinderUniformExpansion.amplitude_sq ht
  have e2 := CylinderUniformExpansion.amplitude_mul_amplitudeDeriv ht
  have e3 := CylinderUniformExpansion.amplitude_mul_amplitudeDeriv2 ht
  have hr := CylinderUniformExpansion.recipSqrt_sq_mul ht
  have hpoly := CylinderUniformExpansion.temme_deriv_succ s (pcfTau t)
  simp only [CylinderUniformExpansion.temmeCoeff, CylinderUniformExpansion.temmeCoeffDeriv,
      CylinderUniformExpansion.temmeCoeffDeriv2] at *
  rw [CylinderUniformExpansion.tau_eq ht] at hpoly ⊢
  set p := CylinderUniformExpansion.recipSqrt t
  set F0 := (pcfTemmePoly s).eval ((t * p - 1)/2)
  set F1 := (derivative (pcfTemmePoly s)).eval ((t * p - 1)/2)
  set F2 := (derivative (derivative (pcfTemmePoly s))).eval ((t * p - 1)/2)
  linear_combination (F2 * (p^6/4) + F1 * (3/2 * t * p^5)) * e1 +
    2 * (F1 * (-(p^3)/2)) * e2 + F0 * e3 + p^3 * hpoly +
    (-p^3*(2*F0 + 8*F1*p*t + F2*p^2*t^2 + F2*p^2 - F2)/4) * hr

/-- The Temme series tends to `1` at `t = ∞`: `∑_{s<N} φ_s(0) u^{-s} = 1`. -/
lemma CylinderUniformExpansion.sum_temme_atTop {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    CylinderUniformExpansion.truncSeries (fun s _ => (pcfTemmePoly s).eval 0) N u 0 = 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold CylinderUniformExpansion.truncSeries
  rw [Finset.sum_range_succ']
  simp only [CylinderUniformExpansion.temme_eval_zero, zero_div, Finset.sum_const_zero, zero_add,
    show pcfTemmePoly 0 = 1 from rfl, eval_one, pow_zero, div_one]

/-- The complex Temme series is the real series `CylinderUniformExpansion.truncSeries`. -/
lemma CylinderUniformExpansion.sum_temme_eq (N : ℕ) (μ t : ℝ) :
    ∑ s ∈ Finset.range N, (((pcfTemmePoly s).eval (pcfTau t) : ℝ) : ℂ) / (μ:ℂ)^(2*s) =
      (CylinderUniformExpansion.truncSeries CylinderUniformExpansion.temmeCoeff N (μ^2) t : ℂ) := by
  rw [CylinderUniformExpansion.truncSeries]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pow_mul]; rfl

/-- Bound `|d/dt φ_N(τ(t))| ≤ K'/2 · (t²-1)^{-3/2}`. -/
lemma CylinderUniformExpansion.abs_temmeCoeffDeriv_le {N : ℕ} {M K' : ℝ}
    (hK' : ∀ x ∈ Icc 0 M, |(derivative (pcfTemmePoly N)).eval x| ≤ K') {t : ℝ} (ht : 1 < t)
    (hτ : pcfTau t ∈ Icc 0 M) :
    |CylinderUniformExpansion.temmeCoeffDeriv N t| ≤ K'/2 * |(1 : Polynomial ℝ).eval t *
        (t^2-1) ^ (-(3/2:ℝ))| := by
  have hy : 0 < t^2-1 := by nlinarith
  rw [CylinderUniformExpansion.temmeCoeffDeriv, eval_one, one_mul, abs_mul,
      CylinderUniformExpansion.recipSqrt_pow 3 ht,
    abs_div, abs_neg, abs_two, abs_of_pos (Real.rpow_pos_of_pos hy _),
    abs_of_pos (Real.rpow_pos_of_pos hy _)]
  have := hK' _ hτ
  have h0 : 0 ≤ (t^2-1) ^ (-((3:ℕ)/2:ℝ)) := (Real.rpow_pos_of_pos hy _).le
  rw [show (-((3:ℕ)/2:ℝ)) = -(3/2:ℝ) by norm_num] at h0 ⊢
  nlinarith

/-- **Temme's form of the uniform expansion** (DLMF 12.10.31), proved through the general
recessive core with coefficients `φ_s(τ(t))`. -/
@[dlmf 12.10.E31]
theorem parabolicCylinderU_temme_uniform {δ : ℝ} (hδ : 0 < δ) :
    HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderU (-μ^2/2)
            (μ*t*Real.sqrt 2)/(pcfH μ*exp (-μ^2*pcfXi t)/(t^2-1:ℂ)^(1/4:ℂ)))
        (fun s t => (((pcfTemmePoly s).eval (pcfTau t):ℝ):ℂ)) (Ici (1+δ)) := by
  set b : ℝ := 1 + δ/2 with hbdef
  have hb : 1 < b := by linarith
  have key : ∀ N : ℕ, 1 ≤ N →
      (fun p : ℝ × ℝ => parabolicCylinderU (-p.1^2/2) (p.1*p.2*Real.sqrt 2) /
      (pcfH p.1 * exp (-p.1^2*pcfXi p.2) / (p.2^2-1:ℂ)^(1/4:ℂ)) -
      ∑ s ∈ Finset.range N, (((pcfTemmePoly s).eval (pcfTau p.2):ℝ):ℂ) / (p.1:ℂ)^(2*s))
      =O[pcfUniformFilter (Ici (1+δ))] (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ))) := by
    intro N hN
    set M := CylinderUniformExpansion.recipSqrt b / 2
    have hτb : ∀ t, b < t → pcfTau t ∈ Icc 0 M := fun t ht => by
      have ht1 : 1 < t := hb.trans ht
      exact ⟨CylinderUniformExpansion.tau_nonneg ht1, (CylinderUniformExpansion.tau_le ht1).trans
        (div_le_div_of_nonneg_right (CylinderUniformExpansion.recipSqrt_anti hb ht.le)
            (by norm_num))⟩
    choose K hK0 hK using fun s => CylinderUniformExpansion.poly_bound (pcfTemmePoly s) M
    obtain ⟨K', hK'0, hK'⟩ := CylinderUniformExpansion.poly_bound (derivative (pcfTemmePoly N)) M
    have hP1 : (1 : Polynomial ℝ).natDegree ≤ 0 := by simp
    have hint1 := fun c (hc : 1 < c) =>
        CylinderLiouvilleGreen.integrableOn_poly_rpow 1 hP1 (e := 3/2)
      (by norm_num) (by norm_num) hc
    obtain ⟨J, hJ0, hJ⟩ :=
        CylinderLiouvilleGreen.tail_poly_rpow 1 hP1 (e := 3/2) (by norm_num) (by norm_num) hb
    have hNi : ∀ c, b < c →
        IntegrableOn (fun t => |CylinderUniformExpansion.temmeCoeffDeriv N t|) (Ioi c) := by
      intro c hc
      refine Integrable.mono' ((hint1 c (hb.trans hc)).const_mul (K'/2)) ?_
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
        have ht1 : 1 < t := hb.trans (hc.trans ht)
        exact (CylinderUniformExpansion.hasDerivAt_temmeCoeff N ht1 |> fun _ =>
          (CylinderUniformExpansion.hasDerivAt_temmeCoeffDeriv N
              ht1).continuousAt.abs).continuousWithinAt
      · rw [Real.norm_eq_abs, abs_abs]
        have ht' : b < t := hc.trans ht
        exact CylinderUniformExpansion.abs_temmeCoeffDeriv_le hK' (hb.trans ht') (hτb t ht')
    set I := K'/2 * J
    have hI : ∀ t, b < t → ∫ x in Ioi t, |CylinderUniformExpansion.temmeCoeffDeriv N x| ≤ I := by
      intro t ht
      calc ∫ x in Ioi t, |CylinderUniformExpansion.temmeCoeffDeriv N x|
          ≤ ∫ x in Ioi t, K'/2 * |(1 : Polynomial ℝ).eval x * (x^2-1) ^ (-(3/2:ℝ))| := by
            refine setIntegral_mono_on (hNi t ht) ((hint1 t (hb.trans ht)).const_mul _)
              measurableSet_Ioi fun x hx => ?_
            have hx' : b < x := ht.trans hx
            exact CylinderUniformExpansion.abs_temmeCoeffDeriv_le hK' (hb.trans hx') (hτb x hx')
        _ = K'/2 * ∫ x in Ioi t, |(1 : Polynomial ℝ).eval x * (x^2-1) ^ (-(3/2:ℝ))| :=
            integral_const_mul _ _
        _ ≤ K'/2 * (J * t ^ (((0:ℕ):ℝ) - 2*(3/2) + 1)) := by
            gcongr; exact hJ t ht.le
        _ ≤ I := by
            have : t ^ (((0:ℕ):ℝ) - 2*(3/2) + 1) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
            have : J * t ^ (((0:ℕ):ℝ) - 2*(3/2) + 1) ≤ J := by nlinarith
            simp only [I]; gcongr
    obtain ⟨V0, hV00, hV⟩ := CylinderLiouvilleGreen.tail_V hb
    set C := I * Real.exp (V0/2) with hCdef
    set KS := ∑ s ∈ Finset.range N, K s
    have hKS : 0 ≤ KS := Finset.sum_nonneg fun s _ => hK0 s
    have hC0 : 0 ≤ C := by positivity
    set μ₀ := max 1 (2*(KS+C)+1)
    have hμ₀ : 1 ≤ μ₀ := le_max_left _ _
    have hμ₀C : 2*((∑ s ∈ Finset.range N, K s) + C) ≤ μ₀^2 := by
      have := le_max_right 1 (2*(KS+C)+1); nlinarith
    have hcore := CylinderUniformExpansion.core (b := b) (A := CylinderLiouvilleGreen.amplitude)
        (A1 := CylinderLiouvilleGreen.amplitudeDeriv) (A2 := CylinderLiouvilleGreen.amplitudeDeriv2)
      (ξ := pcfXi) (fun t ht => CylinderLiouvilleGreen.amplitude_pos (hb.trans ht))
      (fun t ht => CylinderLiouvilleGreen.hasDerivAt_amplitude (hb.trans ht))
      (fun t ht => CylinderLiouvilleGreen.hasDerivAt_amplitudeDeriv (hb.trans ht))
      (CylinderLiouvilleGreen.continuousOn_amplitudeDeriv2.mono (Ioi_subset_Ioi hb.le))
      (fun t ht => by rw [CylinderLiouvilleGreen.amplitude_sq_recip (hb.trans ht)];
                      exact CylinderLiouvilleGreen.hasDerivAt_xi (hb.trans ht))
      (fun c hc => CylinderLiouvilleGreen.integrableOn_V (hb.trans hc)) (fun t ht => hV t ht.le)
      CylinderLiouvilleGreen.tendsto_amplitude hN (a := CylinderUniformExpansion.temmeCoeff)
          (ad := CylinderUniformExpansion.temmeCoeffDeriv)
          (ad2 := CylinderUniformExpansion.temmeCoeffDeriv2)
      (l := fun s => (pcfTemmePoly s).eval 0)
      (fun s _ t ht => CylinderUniformExpansion.hasDerivAt_temmeCoeff s (hb.trans ht))
      (fun s _ t ht => CylinderUniformExpansion.hasDerivAt_temmeCoeffDeriv s (hb.trans ht))
      (fun s _ => (CylinderUniformExpansion.continuousOn_temmeCoeffDeriv2 s).mono
          (Ioi_subset_Ioi hb.le))
      (fun t => by simp [CylinderUniformExpansion.temmeCoeff, pcfTemmePoly])
      (fun t _ => by simp [CylinderUniformExpansion.temmeCoeffDeriv, pcfTemmePoly])
      (fun s _ t ht => CylinderUniformExpansion.temme_recursion s (hb.trans ht)) hNi hI (K := K)
      (fun s _ t ht => hK s _ (hτb t ht))
      (fun s _ => ((pcfTemmePoly s).continuous.tendsto 0).comp CylinderUniformExpansion.tendsto_tau)
      (U := fun μ t => parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2))
      (U' := fun μ t => (μ:ℂ) * Real.sqrt 2 * parabolicCylinderUDeriv (-μ^2/2) (μ*t*Real.sqrt 2))
      (H := fun μ => pcfH μ) (fun μ t _ => CylinderLiouvilleGreen.hasDerivAt_U μ t)
      (fun μ t ht => (CylinderLiouvilleGreen.hasDerivAt_U' μ t).congr_deriv (by
        rw [CylinderLiouvilleGreen.amplitude_pow_four_recip (hb.trans ht)]))
      (fun μ hμ => CylinderLiouvilleGreen.tendsto_U_div (by linarith)) le_rfl hμ₀ hμ₀C
    refine IsBigO.of_bound C (CylinderLiouvilleGreen.eventually_uniform μ₀ fun μ hμ t ht => ?_)
    have hμ0 : 0 < μ := by linarith
    have ht1 : 1 < t := by have : 1 + δ ≤ t := ht; linarith
    have htb : b < t := by have : 1 + δ ≤ t := ht; linarith
    obtain ⟨-, ε, ε', hε⟩ := hcore μ hμ
    obtain ⟨hεb, -, hU, -⟩ := hε t htb
    rw [CylinderUniformExpansion.sum_temme_atTop hN] at hU
    have hh0 : pcfH μ ≠ 0 := by rw [CylinderLiouvilleGreen.pcfH_eq hμ0];
                                exact_mod_cast (CylinderLiouvilleGreen.normalizer_pos hμ0).ne'
    have hAe : ((CylinderLiouvilleGreen.amplitude t *
        Real.exp (-(μ^2 * pcfXi t)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (CylinderLiouvilleGreen.amplitude_pos ht1) (Real.exp_pos _)).ne'
    simp only
    rw [CylinderLiouvilleGreen.denominator_eq ht1, CylinderUniformExpansion.sum_temme_eq,
        CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul hμ0, hU]
    have heq : pcfH μ / ((1:ℝ):ℂ) *
        ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * pcfXi t)) *
        (CylinderUniformExpansion.truncSeries CylinderUniformExpansion.temmeCoeff N (μ^2) t +
            ε t) : ℝ) : ℂ) /
        (pcfH μ * ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * pcfXi t)) : ℝ) : ℂ)) -
        (CylinderUniformExpansion.truncSeries CylinderUniformExpansion.temmeCoeff N (μ^2) t : ℂ) =
            (ε t : ℂ) := by
      push_cast
      have hA0 : (CylinderLiouvilleGreen.amplitude t : ℂ) ≠ 0 := by
          exact_mod_cast (CylinderLiouvilleGreen.amplitude_pos ht1).ne'
      field_simp
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
    exact hεb
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 := key 1 le_rfl
    have hb : (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*(1:ℕ):ℤ))) =O[pcfUniformFilter (Ici (1+δ))]
        (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*(0:ℕ):ℤ))) := by
      refine IsBigO.of_bound 1 (CylinderLiouvilleGreen.eventually_uniform 1 fun μ hμ t _ => ?_)
      rw [CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul (by linarith),
          CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul (by linarith)]
      simp only [pow_zero, inv_one, one_mul, pow_one]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hc : (fun _ : ℝ × ℝ => (1:ℂ)) =O[pcfUniformFilter (Ici (1+δ))]
        (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*(0:ℕ):ℤ))) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun p => by simp)
    refine ((h1.trans hb).add hc).congr_left fun p => ?_
    simp [pcfTemmePoly]
  · exact key N hN

end DLMF.Confluent
end
