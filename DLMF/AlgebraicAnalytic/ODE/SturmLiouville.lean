/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import DLMFMathlib.Analysis.ODE.LiouvilleGreenInterval

/-!
# Sturm–Liouville systems and the Liouville normal form (DLMF §1.13(viii))

The Sturm–Liouville equation 1.13.26 `(p u')' + (λρ - q) u = 0` on `[a, b]` with unmixed
(1.13.27) or periodic (1.13.28) boundary conditions, and its Liouville normal form.

## Main results

* `regularSturmLiouville_eigenvalues`: the eigenvalues of a regular system form a sequence
  tending to `+∞`.
* `liouville_normal_form`, `liouville_normal_form'`: the Liouville transformation 1.13.30
  `t = ∫_a^x √(ρ/p)`, `w(t) = u(x) (pρ)^{1/4}` to the normal form 1.13.29
  `ẅ + (λ - q̂(t)) w = 0` with `q̂` as in 1.13.31.
* `liouville_nodes`, `liouville_eigenvalues_unmixed`, `liouville_eigenvalues_periodic`: the
  correspondence of nodes and eigenvalues under the transformation.

## Implementation notes

The transformation is stated with `m = (pρ)^{1/4}`, `T(x) = ∫_a^x √(ρ/p)` and its inverse `X`
given by hypotheses, so that no new definitions are needed.

DLMF §1.13(viii) also says that periodic boundary conditions are carried to periodic ones. This
holds only when `pρ`, its derivative and `ρ/p` agree at `a` and `b` (for example for
`(b - a)`-periodic coefficients), since `w(0) = m(a) u(a)` and `w(c) = m(b) u(b)`; the periodic
statement carries these hypotheses. The normal-form calculation uses the local inverse
theorem for `T` and the transformed flux `m w' - w m' = (p u') ∘ X`.
-/

public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DLMF.AlgebraicAnalytic

/-- DLMF §1.13(viii): a regular Sturm–Liouville system 1.13.26–1.13.27 on `[a, b]`, with `p` of
class `C¹`, `q`, `ρ` continuous and `p, ρ > 0` on `[a, b]`, has infinitely many eigenvalues;
they are bounded below and only finitely many lie below any given bound, so they form a
sequence `λ₀ < λ₁ < ⋯ → ∞`. -/
@[dlmf 1.13.viii]
theorem regularSturmLiouville_eigenvalues {p q ρ : ℝ → ℝ} {a b α α' β β' : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hρ : ContinuousOn ρ (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < p x ∧ 0 < ρ x)
    (hα : α ≠ 0 ∨ α' ≠ 0) (hβ : β ≠ 0 ∨ β' ≠ 0) :
    {lam | IsRegularSturmLiouvilleEigenvalue p q ρ a b α α' β β' lam}.Infinite ∧
      BddBelow {lam | IsRegularSturmLiouvilleEigenvalue p q ρ a b α α' β β' lam} ∧
      ∀ c, ({lam | IsRegularSturmLiouvilleEigenvalue p q ρ a b α α' β β' lam} ∩ Iio c).Finite := by
  sorry

/-- Liouville normal form (DLMF 1.13.29–1.13.31), stronger than DLMF, which also assumes `q`
continuous on `(a, b)`: let `p, ρ > 0` be of class `C²` on `(a, b)`, let `T` be a primitive of
`√(ρ/p)` on `(a, b)` with `X` its inverse (`T(X t) = t`, `X t ∈ (a, b)` for `t ∈ T '' (a, b)`),
and `m = (pρ)^{1/4}`. If `u` solves 1.13.26 on `(a, b)`, then `w(t) = u(X t) m(X t)` solves
`ẅ + (λ - q̂(t)) w = 0` (1.13.29) on `T '' (a, b)`, where `q̂ = q/ρ + m⁻¹ d²m/dt²` (1.13.31) with
`m` as a function of `t`. -/
@[dlmf 1.13.E29 "stronger than DLMF: q need not be continuous",
  dlmf 1.13.E30 "stronger than DLMF: q need not be continuous",
  dlmf 1.13.E31 "stronger than DLMF: q need not be continuous"]
theorem liouville_normal_form' {p q ρ T X u : ℝ → ℝ} {a b lam : ℝ}
    (hp : ContDiffOn ℝ 2 p (Ioo a b)) (hρ : ContDiffOn ℝ 2 ρ (Ioo a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < p x ∧ 0 < ρ x)
    (hT : ∀ x ∈ Ioo a b, HasDerivAt T (Real.sqrt (ρ x / p x)) x)
    (hX : ∀ t ∈ T '' Ioo a b, X t ∈ Ioo a b ∧ T (X t) = t)
    (hu : IsSturmLiouvilleSolutionOn p q ρ lam u (Ioo a b)) :
    ∀ t ∈ T '' Ioo a b,
      let m : ℝ → ℝ := fun t => (p (X t) * ρ (X t)) ^ (1 / 4 : ℝ)
      let w : ℝ → ℝ := fun t => u (X t) * m t
      DifferentiableAt ℝ w t ∧
        HasDerivAt (deriv w)
          (-(lam - (q (X t) / ρ (X t) + (m t)⁻¹ * iteratedDeriv 2 m t)) * w t) t := by
  let J := Ioo a b
  let V := T '' J
  let D (x : ℝ) := Real.sqrt (ρ x / p x)
  let M (x : ℝ) := (p x * ρ x) ^ (1 / 4 : ℝ)
  have hDpos (x : ℝ) (hx : x ∈ J) : 0 < D x :=
    Real.sqrt_pos.2 (div_pos (hpos x hx).2 (hpos x hx).1)
  have hDiffD : ContDiffOn ℝ 1 D J :=
    ((hρ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).div (hp.of_le (by norm_num))
      (fun x hx => (hpos x hx).1.ne')).sqrt
      (fun x hx => (div_pos (hpos x hx).2 (hpos x hx).1).ne')
  have hDiffM : ContDiffOn ℝ 2 M J :=
    (hp.mul hρ).rpow_const_of_ne (fun x hx => (mul_pos (hpos x hx).1 (hpos x hx).2).ne')
  have hDiffT : DifferentiableOn ℝ T J := fun x hx =>
    (hT x hx).differentiableAt.differentiableWithinAt
  have hTmono : StrictMonoOn T J :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo a b) hDiffT.continuousOn
      (fun x hx => (hT x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hDpos x (interior_subset hx))
  have hTC : ContDiffOn ℝ 1 T J := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hDiffT, fun h => by norm_num at h, ?_⟩
    exact (hDiffD.of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)).congr fun x hx => (hT x hx).deriv
  have hTS (x : ℝ) (hx : x ∈ J) : HasStrictDerivAt T (D x) x :=
    (hTC.contDiffAt (isOpen_Ioo.mem_nhds hx)).hasStrictDerivAt (hT x hx) (by norm_num)
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨x, hx, rfl⟩
    rw [← (hTS x hx).map_nhds_eq (hDpos x hx).ne']
    exact Filter.image_mem_map (isOpen_Ioo.mem_nhds hx)
  have hXD (t : ℝ) (ht : t ∈ V) : HasDerivAt X (D (X t))⁻¹ t := by
    obtain ⟨hx, htback⟩ := hX t ht
    have hXlt : ∀ᶠ y in 𝓝 (X t), X (T y) = y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hy' : T y ∈ V := ⟨y, hy, rfl⟩
      exact hTmono.injOn (hX _ hy').1 hy (hX _ hy').2
    simpa only [htback] using
      ((hTS (X t) hx).to_local_left_inverse (hDpos _ hx).ne' hXlt).hasDerivAt
  have hMscale (x : ℝ) (hx : x ∈ J) :
      M x ^ 2 * (D x)⁻¹ = p x ∧ ρ x * (D x)⁻¹ = M x ^ 2 := by
    obtain ⟨hp0, hρ0⟩ := hpos x hx
    have hρρ : Real.sqrt (ρ x) ≠ 0 := (Real.sqrt_pos.2 hρ0).ne'
    have hM2 : M x ^ 2 = Real.sqrt (p x) * Real.sqrt (ρ x) := by
      dsimp only [M]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hp0.le hρ0.le)]
      norm_num only [Nat.cast_ofNat]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hp0.le]
    rw [hM2]
    dsimp only [D]
    rw [Real.sqrt_div hρ0.le, inv_div]
    constructor
    · calc
        _ = Real.sqrt (p x) * Real.sqrt (p x) := by field_simp
        _ = p x := Real.mul_self_sqrt hp0.le
    · calc
        _ = (Real.sqrt (ρ x) * Real.sqrt (ρ x)) * (Real.sqrt (p x) / Real.sqrt (ρ x)) := by
          rw [Real.mul_self_sqrt hρ0.le]
        _ = _ := by field_simp
  have huD (x : ℝ) (hx : x ∈ J) : DifferentiableAt ℝ (deriv u) x := by
    have hp0 := (hpos x hx).1.ne'
    have hd := ((hu x hx).2.differentiableAt.div
      ((hp.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)) hp0)
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (mul_div_cancel_left₀ _ (hpos y hy).1.ne').symm
  intro t ht
  let m (t : ℝ) := M (X t)
  let w (t : ℝ) := u (X t) * m t
  change DifferentiableAt ℝ w t ∧
    HasDerivAt (deriv w)
      (-(lam - (q (X t) / ρ (X t) + (m t)⁻¹ * iteratedDeriv 2 m t)) * w t) t
  have hx := (hX t ht).1
  have hMD {s : ℝ} (hs : s ∈ V) :
      HasDerivAt m (deriv M (X s) * (D (X s))⁻¹) s := by
    have hd := (hDiffM.contDiffAt (isOpen_Ioo.mem_nhds (hX s hs).1)).differentiableAt (by norm_num)
    exact hd.hasDerivAt.comp s (hXD s hs)
  have huX {s : ℝ} (hs : s ∈ V) :
      HasDerivAt (fun r => u (X r)) (deriv u (X s) * (D (X s))⁻¹) s :=
    (hu _ (hX s hs).1).1.hasDerivAt.comp s (hXD s hs)
  have hwD {s : ℝ} (hs : s ∈ V) :
      HasDerivAt w (deriv u (X s) * (D (X s))⁻¹ * m s + u (X s) * deriv m s) s := by
    simpa only [← (hMD hs).deriv] using (huX hs).fun_mul (hMD hs)
  have hDinv : DifferentiableAt ℝ (fun s => (D (X s))⁻¹) t := by
    refine (((hDiffD.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
      (by norm_num)).comp t (hXD t ht).differentiableAt).inv (hDpos _ hx).ne'
  have hMd : DifferentiableAt ℝ (deriv m) t := by
    have hM' : ContDiffAt ℝ 1 (deriv M) (X t) :=
      (hDiffM.contDiffAt (isOpen_Ioo.mem_nhds hx)).derivWithin (by norm_num)
    have h' : DifferentiableAt ℝ (fun s => deriv M (X s) * (D (X s))⁻¹) t :=
      ((hM'.differentiableAt (by norm_num)).comp t (hXD t ht).differentiableAt).mul hDinv
    apply h'.congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds ht] with s hs
    exact (hMD hs).deriv
  have hWd : DifferentiableAt ℝ (deriv w) t := by
    have h' := ((((huD (X t) hx).comp t (hXD t ht).differentiableAt).mul hDinv).mul
      (hMD ht).differentiableAt).add ((huX ht).differentiableAt.mul hMd)
    apply h'.congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds ht] with s hs
    exact (hwD hs).deriv
  have hFlux : (fun s => m s * deriv w s - w s * deriv m s) =ᶠ[𝓝 t]
      fun s => p (X s) * deriv u (X s) := by
    filter_upwards [hV.mem_nhds ht] with s hs
    rw [(hwD hs).deriv]
    calc
      _ = (m s ^ 2 * (D (X s))⁻¹) * deriv u (X s) := by dsimp only [w]; ring
      _ = _ := by rw [(hMscale (X s) (hX s hs).1).1]
  have hLeft := ((hMD ht).fun_mul hWd.hasDerivAt).sub
    ((hwD ht).fun_mul hMd.hasDerivAt)
  have hRight :=
    (((hu _ hx).2.comp t (hXD t ht)).congr_of_eventuallyEq hFlux)
  have hbal : m t * deriv (deriv w) t - w t * deriv (deriv m) t =
      ((q (X t) - lam * ρ (X t)) * u (X t)) * (D (X t))⁻¹ := by
    have heq := hLeft.unique hRight
    rw [← (hMD ht).deriv, ← (hwD ht).deriv] at heq
    linear_combination heq
  refine ⟨(hwD ht).differentiableAt, hWd.hasDerivAt.congr_deriv ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hm0 : m t ≠ 0 := (Real.rpow_pos_of_pos (mul_pos (hpos _ hx).1 (hpos _ hx).2) _).ne'
  have hρ0 := (hpos _ hx).2.ne'
  have hρm : ρ (X t) * (D (X t))⁻¹ = m t ^ 2 := (hMscale _ hx).2
  have hbal' : m t * deriv (deriv w) t - w t * deriv (deriv m) t =
      (q (X t) / ρ (X t) - lam) * u (X t) * m t ^ 2 := by
    rw [hbal, ← hρm]
    field_simp
  have hwval : w t = u (X t) * m t := rfl
  apply mul_left_cancel₀ hm0
  calc
    _ = w t * deriv (deriv m) t + (q (X t) / ρ (X t) - lam) * u (X t) * m t ^ 2 := by
      linarith only [hbal']
    _ = _ := by
      rw [hwval]
      field_simp [hm0]
      ring

/-- DLMF 1.13.29–1.13.31 (Liouville normal form): let `p, ρ > 0` be of class `C²` and `q`
continuous on `(a, b)`, let `T` be a primitive of `√(ρ/p)` on `(a, b)` with `X` its inverse
(`T(X t) = t`, `X t ∈ (a, b)` for `t ∈ T '' (a, b)`), and `m = (pρ)^{1/4}`. If `u` solves
1.13.26 on `(a, b)`, then `w(t) = u(X t) m(X t)` solves `ẅ + (λ - q̂(t)) w = 0` (1.13.29) on
`T '' (a, b)`, where `q̂ = q/ρ + m⁻¹ d²m/dt²` (1.13.31) with `m` as a function of `t`. -/
@[dlmf 1.13.E29, dlmf 1.13.E30, dlmf 1.13.E31]
theorem liouville_normal_form {p q ρ T X u : ℝ → ℝ} {a b lam : ℝ}
    (hp : ContDiffOn ℝ 2 p (Ioo a b)) (hρ : ContDiffOn ℝ 2 ρ (Ioo a b))
    (_hq : ContinuousOn q (Ioo a b)) (hpos : ∀ x ∈ Ioo a b, 0 < p x ∧ 0 < ρ x)
    (hT : ∀ x ∈ Ioo a b, HasDerivAt T (Real.sqrt (ρ x / p x)) x)
    (hX : ∀ t ∈ T '' Ioo a b, X t ∈ Ioo a b ∧ T (X t) = t)
    (hu : IsSturmLiouvilleSolutionOn p q ρ lam u (Ioo a b)) :
    ∀ t ∈ T '' Ioo a b,
      let m : ℝ → ℝ := fun t => (p (X t) * ρ (X t)) ^ (1 / 4 : ℝ)
      let w : ℝ → ℝ := fun t => u (X t) * m t
      DifferentiableAt ℝ w t ∧
        HasDerivAt (deriv w)
          (-(lam - (q (X t) / ρ (X t) + (m t)⁻¹ * iteratedDeriv 2 m t)) * w t) t :=
  liouville_normal_form' hp hρ hpos hT hX hu

/-- DLMF §1.13(viii), the nodes: if `T` maps `(a, b)` bijectively onto `(0, c)` and
`w(T x) = u(x) m(x)` with `m > 0`, then `u` on `(a, b)` and `w` on `(0, c)` have the same
number of zeros (possibly infinite). -/
@[dlmf 1.13.viii]
theorem liouville_nodes {T u w m : ℝ → ℝ} {a b c : ℝ} (hT : BijOn T (Ioo a b) (Ioo 0 c))
    (hm : ∀ x ∈ Ioo a b, 0 < m x) (hw : ∀ x ∈ Ioo a b, w (T x) = u x * m x) :
    {t ∈ Ioo 0 c | w t = 0}.encard = {x ∈ Ioo a b | u x = 0}.encard := by
  have himage : {t ∈ Ioo 0 c | w t = 0} = T '' {x ∈ Ioo a b | u x = 0} := by
    ext t
    constructor
    · rintro ⟨ht, hwt⟩
      obtain ⟨x, hx, rfl⟩ := hT.surjOn ht
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rw [hw x hx] at hwt
      exact (mul_eq_zero.mp hwt).resolve_right (hm x hx).ne'
    · rintro ⟨x, ⟨hx, hux⟩, rfl⟩
      exact ⟨hT.mapsTo hx, by rw [hw x hx, hux, zero_mul]⟩
  rw [himage, (hT.injOn.mono (sep_subset _ _)).encard_image]

/-- For `p, ρ > 0` and `M = (pρ)^{1/4}`: `ρ / √(ρ/p) = M²` and `M² / √(ρ/p) = p`. -/
theorem liouville_scale {p ρ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) :
    ρ * (Real.sqrt (ρ / p))⁻¹ = ((p * ρ) ^ (1 / 4 : ℝ)) ^ 2 ∧
      ((p * ρ) ^ (1 / 4 : ℝ)) ^ 2 * (Real.sqrt (ρ / p))⁻¹ = p := by
  have hM2 : ((p * ρ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt p * Real.sqrt ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hp.le hρ.le)]
    norm_num only [Nat.cast_ofNat]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hp.le]
  have hρρ : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  rw [hM2, Real.sqrt_div hρ.le, inv_div]
  constructor
  · calc
      _ = (Real.sqrt ρ * Real.sqrt ρ) * (Real.sqrt p / Real.sqrt ρ) := by
        rw [Real.mul_self_sqrt hρ.le]
      _ = _ := by field_simp
  · calc
      _ = Real.sqrt p * Real.sqrt p := by field_simp
      _ = p := Real.mul_self_sqrt hp.le

/-- The Liouville variable `T` (with `T' = √(ρ/p) > 0` continuous) is strictly increasing, its
left inverse `X` has derivative `1/T'(x)` at `T x`, and `T ∘ X = id` near every `T x`. -/
theorem liouville_inverse {p ρ T X : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (hρ : ContDiff ℝ 2 ρ)
    (hpos : ∀ x, 0 < p x ∧ 0 < ρ x) (hT : ∀ x, HasDerivAt T (Real.sqrt (ρ x / p x)) x)
    (hX : ∀ x, X (T x) = x) :
    StrictMono T ∧ (∀ x, HasDerivAt X (Real.sqrt (ρ x / p x))⁻¹ (T x)) ∧
      ∀ x, ∀ᶠ s in 𝓝 (T x), T (X s) = s := by
  have hDpos (x : ℝ) : 0 < Real.sqrt (ρ x / p x) :=
    Real.sqrt_pos.2 (div_pos (hpos x).2 (hpos x).1)
  have hDc : Continuous fun x => Real.sqrt (ρ x / p x) :=
    (hρ.continuous.div hp.continuous fun x => (hpos x).1.ne').sqrt
  have hTS (x : ℝ) : HasStrictDerivAt T (Real.sqrt (ρ x / p x)) x :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall hT) hDc.continuousAt
  refine ⟨strictMono_of_hasDerivAt_pos hT hDpos, fun x =>
    ((hTS x).to_local_left_inverse (hDpos x).ne' (Eventually.of_forall hX)).hasDerivAt,
    fun x => ?_⟩
  rw [← (hTS x).map_nhds_eq (hDpos x).ne']
  exact Filter.eventually_map.mpr (Eventually.of_forall fun y => by rw [hX])

/-- Pointwise Liouville transformation: with `p, ρ > 0` of class `C²` on `ℝ`, `T' = √(ρ/p)`,
`X ∘ T = id` and `m = (pρ)^{1/4} ∘ X`, if `u` is differentiable near `x₀` and `p u'` has
derivative `L` at `x₀`, then `w = (u ∘ X) m` is differentiable near `T x₀` with
`w'(T x₀) = (u'(x₀) M(x₀) + u(x₀) M'(x₀)) / T'(x₀)`, and `w'` has a derivative `W` at `T x₀`
with `m W - w m'' = L / T'(x₀)` there. -/
theorem liouville_transfer_at {p ρ T X u : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (hρ : ContDiff ℝ 2 ρ)
    (hpos : ∀ x, 0 < p x ∧ 0 < ρ x) (hT : ∀ x, HasDerivAt T (Real.sqrt (ρ x / p x)) x)
    (hX : ∀ x, X (T x) = x) {x₀ L : ℝ} (hu : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ u y)
    (hL : HasDerivAt (fun y => p y * deriv u y) L x₀) :
    let M : ℝ → ℝ := fun x => (p x * ρ x) ^ (1 / 4 : ℝ)
    let m : ℝ → ℝ := fun t => M (X t)
    let w : ℝ → ℝ := fun t => u (X t) * m t
    HasDerivAt w ((deriv u x₀ * M x₀ + u x₀ * deriv M x₀) * (Real.sqrt (ρ x₀ / p x₀))⁻¹)
        (T x₀) ∧
      ∃ W, HasDerivAt (deriv w) W (T x₀) ∧
        m (T x₀) * W - w (T x₀) * iteratedDeriv 2 m (T x₀) =
          L * (Real.sqrt (ρ x₀ / p x₀))⁻¹ := by
  intro M m w
  let D (x : ℝ) := Real.sqrt (ρ x / p x)
  have hDpos (x : ℝ) : 0 < D x := Real.sqrt_pos.2 (div_pos (hpos x).2 (hpos x).1)
  have hDiffD : ContDiff ℝ 1 D :=
    ((hρ.of_le (by norm_num)).div (hp.of_le (by norm_num)) (fun x => (hpos x).1.ne')).sqrt
      (fun x => (div_pos (hpos x).2 (hpos x).1).ne')
  have hDiffM : ContDiff ℝ 2 M :=
    (hp.mul hρ).rpow_const_of_ne (fun x => (mul_pos (hpos x).1 (hpos x).2).ne')
  obtain ⟨-, hXD', hev⟩ := liouville_inverse hp hρ hpos hT hX
  have hXD {s : ℝ} (hs : T (X s) = s) : HasDerivAt X (D (X s))⁻¹ s := by
    have h := hXD' (X s); rwa [hs] at h
  have hXt : Tendsto X (𝓝 (T x₀)) (𝓝 x₀) := by
    have h := (hXD' x₀).continuousAt.tendsto; rwa [hX] at h
  have hev' : ∀ᶠ s in 𝓝 (T x₀), T (X s) = s ∧ DifferentiableAt ℝ u (X s) :=
    (hev x₀).and (hXt.eventually hu)
  have huD : DifferentiableAt ℝ (deriv u) x₀ := by
    have h := hL.differentiableAt.div ((hp.differentiable (by norm_num)) x₀) (hpos x₀).1.ne'
    convert h using 1
    funext y
    exact (mul_div_cancel_left₀ _ (hpos y).1.ne').symm
  have hMD {s : ℝ} (hs : T (X s) = s) :
      HasDerivAt m (deriv M (X s) * (D (X s))⁻¹) s :=
    ((hDiffM.differentiable (by norm_num)) (X s)).hasDerivAt.comp s (hXD hs)
  have huX {s : ℝ} (hs : T (X s) = s) (hd : DifferentiableAt ℝ u (X s)) :
      HasDerivAt (fun r => u (X r)) (deriv u (X s) * (D (X s))⁻¹) s :=
    hd.hasDerivAt.comp s (hXD hs)
  have hwD {s : ℝ} (hs : T (X s) = s) (hd : DifferentiableAt ℝ u (X s)) :
      HasDerivAt w (deriv u (X s) * (D (X s))⁻¹ * m s + u (X s) * deriv m s) s := by
    simpa only [← (hMD hs).deriv] using (huX hs hd).fun_mul (hMD hs)
  set t := T x₀
  have hxt : X t = x₀ := hX x₀
  have hd0 : DifferentiableAt ℝ u x₀ := hu.self_of_nhds
  have hs0 : T (X t) = t := by rw [hxt]
  have hDinv : DifferentiableAt ℝ (fun s => (D (X s))⁻¹) t :=
    (((hDiffD.differentiable (by norm_num)) (X t)).comp t (hXD hs0).differentiableAt).inv
      (hDpos _).ne'
  have hMd : DifferentiableAt ℝ (deriv m) t := by
    have hM' : ContDiff ℝ 1 (deriv M) := hDiffM.iterate_deriv' 1 1
    have h' : DifferentiableAt ℝ (fun s => deriv M (X s) * (D (X s))⁻¹) t :=
      (((hM'.differentiable (by norm_num)) (X t)).comp t (hXD hs0).differentiableAt).mul hDinv
    apply h'.congr_of_eventuallyEq
    filter_upwards [hev x₀] with s hs
    exact (hMD hs).deriv
  have hWd : DifferentiableAt ℝ (deriv w) t := by
    have h' := ((((hxt ▸ huD).comp t (hXD hs0).differentiableAt).mul hDinv).mul
      (hMD hs0).differentiableAt).add ((huX hs0 (hxt ▸ hd0)).differentiableAt.mul hMd)
    apply h'.congr_of_eventuallyEq
    filter_upwards [hev'] with s hs
    exact (hwD hs.1 hs.2).deriv
  have hFlux : (fun s => m s * deriv w s - w s * deriv m s) =ᶠ[𝓝 t]
      fun s => p (X s) * deriv u (X s) := by
    filter_upwards [hev'] with s hs
    rw [(hwD hs.1 hs.2).deriv]
    calc
      _ = (M (X s) ^ 2 * (D (X s))⁻¹) * deriv u (X s) := by dsimp only [w, m]; ring
      _ = _ := by rw [(liouville_scale (hpos (X s)).1 (hpos (X s)).2).2]
  have hLeft := ((hMD hs0).fun_mul hWd.hasDerivAt).sub
    ((hwD hs0 (hxt ▸ hd0)).fun_mul hMd.hasDerivAt)
  have hRight := (((hxt ▸ hL).comp t (hXD hs0)).congr_of_eventuallyEq hFlux)
  refine ⟨?_, deriv (deriv w) t, hWd.hasDerivAt, ?_⟩
  · have h := hwD hs0 (hxt ▸ hd0)
    rw [(hMD hs0).deriv, hxt] at h
    convert h using 1
    dsimp only [m]
    rw [hxt]
    ring
  · have heq := hLeft.unique hRight
    rw [← (hMD hs0).deriv, ← (hwD hs0 (hxt ▸ hd0)).deriv, hxt] at heq
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    linear_combination heq

/-- Gluing one-sided derivatives at `a` for `x ↦ if x < a then f x else g x`. -/
theorem hasDerivAt_ite_lt {f g : ℝ → ℝ} {a f' : ℝ} (hf : HasDerivWithinAt f f' (Iic a) a)
    (hg : HasDerivWithinAt g f' (Ici a) a) (h : f a = g a) :
    HasDerivAt (fun x => if x < a then f x else g x) f' a := by
  have h1 : HasDerivWithinAt (fun x => if x < a then f x else g x) f' (Iic a) a :=
    hf.congr (fun x hx => by
      rcases (mem_Iic.mp hx).lt_or_eq with hlt | rfl
      · simp only [hlt, ite_true]
      · simp only [lt_irrefl, ite_false, h]) (by simp only [lt_irrefl, ite_false, h])
  have h2 : HasDerivWithinAt (fun x => if x < a then f x else g x) f' (Ici a) a :=
    hg.congr (fun x hx => by simp only [not_lt.mpr (mem_Ici.mp hx), ite_false])
      (by simp only [lt_irrefl, ite_false])
  have h3 := h1.union h2
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3

/-- Gluing one-sided derivatives at `b` for `x ↦ if b < x then f x else g x`. -/
theorem hasDerivAt_ite_gt {f g : ℝ → ℝ} {b f' : ℝ} (hf : HasDerivWithinAt f f' (Ici b) b)
    (hg : HasDerivWithinAt g f' (Iic b) b) (h : f b = g b) :
    HasDerivAt (fun x => if b < x then f x else g x) f' b := by
  have h1 : HasDerivWithinAt (fun x => if b < x then f x else g x) f' (Ici b) b :=
    hf.congr (fun x hx => by
      rcases (mem_Ici.mp hx).lt_or_eq with hlt | rfl
      · simp only [hlt, ite_true]
      · simp only [lt_irrefl, ite_false, h]) (by simp only [lt_irrefl, ite_false, h])
  have h2 : HasDerivWithinAt (fun x => if b < x then f x else g x) f' (Iic b) b :=
    hg.congr (fun x hx => by simp only [not_lt.mpr (mem_Iic.mp hx), ite_false])
      (by simp only [lt_irrefl, ite_false])
  have h3 := h2.union h1
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3

/-- The quadratic Taylor polynomial `c₀ + c₁ (x - a) + c₂/2 (x - a)²` has derivative
`c₁ + c₂ (x - a)`. -/
theorem hasDerivAt_quadratic (a c₀ c₁ c₂ x : ℝ) :
    HasDerivAt (fun x => c₀ + c₁ * (x - a) + c₂ / 2 * (x - a) ^ 2) (c₁ + c₂ * (x - a)) x := by
  have h1 : HasDerivAt (fun x => x - a) 1 x := (hasDerivAt_id' x).sub_const a
  have h2 : HasDerivAt (fun x => (x - a) ^ 2) (2 * (x - a)) x := by simpa using h1.fun_pow 2
  convert ((h1.const_mul c₁).const_add c₀).fun_add (h2.const_mul (c₂ / 2)) using 1
  ring

/-- A function that is differentiable on `[a, b]` and whose derivative is differentiable at `a`
and `b` agrees on `[a, b]` with a function that is differentiable near every point of `[a, b]`
(quadratic Taylor extension outside `[a, b]`), with the same first and second derivatives at
`a` and `b`. -/
theorem exists_extension_of_differentiableAt_deriv {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ∀ x ∈ Icc a b, DifferentiableAt ℝ g x) (hga : DifferentiableAt ℝ (deriv g) a)
    (hgb : DifferentiableAt ℝ (deriv g) b) :
    ∃ g' : ℝ → ℝ, EqOn g' g (Icc a b) ∧ (∀ x ∈ Ioo a b, g' =ᶠ[𝓝 x] g) ∧
      (∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g' y) ∧
      deriv g' a = deriv g a ∧ deriv g' b = deriv g b ∧
      HasDerivAt (deriv g') (deriv (deriv g) a) a ∧
      HasDerivAt (deriv g') (deriv (deriv g) b) b := by
  set ka := deriv (deriv g) a
  set kb := deriv (deriv g) b
  let Pa : ℝ → ℝ := fun x => g a + deriv g a * (x - a) + ka / 2 * (x - a) ^ 2
  let Pb : ℝ → ℝ := fun x => g b + deriv g b * (x - b) + kb / 2 * (x - b) ^ 2
  let G : ℝ → ℝ := fun x => if x < a then Pa x else if b < x then Pb x else g x
  have hPa (x : ℝ) : HasDerivAt Pa (deriv g a + ka * (x - a)) x := hasDerivAt_quadratic _ _ _ _ x
  have hPb (x : ℝ) : HasDerivAt Pb (deriv g b + kb * (x - b)) x := hasDerivAt_quadratic _ _ _ _ x
  have hlin (c₁ c₂ a x : ℝ) : HasDerivAt (fun x => c₁ + c₂ * (x - a)) c₂ x := by
    simpa using (((hasDerivAt_id x).sub_const a).const_mul c₂).const_add c₁
  have hEq : EqOn G g (Icc a b) := fun x hx => by
    simp only [G, not_lt.mpr hx.1, not_lt.mpr hx.2, ite_false]
  have hIoo (x : ℝ) (hx : x ∈ Ioo a b) : G =ᶠ[𝓝 x] g := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hEq (Ioo_subset_Icc_self hy)
  have hlt (y : ℝ) (hy : y < a) : G =ᶠ[𝓝 y] Pa := by
    filter_upwards [Iio_mem_nhds hy] with z hz
    simp only [G, show z < a from hz, ite_true]
  have hgt (y : ℝ) (hy : b < y) : G =ᶠ[𝓝 y] Pb := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    simp only [G, not_lt.mpr (hab.trans (show b < z from hz)).le,
      show b < z from hz, ite_true, ite_false]
  have hGa : G =ᶠ[𝓝 a] fun x => if x < a then Pa x else g x := by
    filter_upwards [Iio_mem_nhds hab] with y hy
    simp only [G]
    split_ifs <;> first | rfl | (exfalso; linarith [mem_Iio.mp hy])
  have hGb : G =ᶠ[𝓝 b] fun x => if b < x then Pb x else g x := by
    filter_upwards [Ioi_mem_nhds hab] with y hy
    simp only [G]
    split_ifs <;> first | rfl | (exfalso; linarith [mem_Ioi.mp hy])
  have hDa : HasDerivAt G (deriv g a) a := by
    refine (hasDerivAt_ite_lt ?_ (hg a ⟨le_rfl, hab.le⟩).hasDerivAt.hasDerivWithinAt
      (by simp [Pa])).congr_of_eventuallyEq hGa
    simpa [Pa] using (hPa a).hasDerivWithinAt (s := Iic a)
  have hDb : HasDerivAt G (deriv g b) b := by
    refine (hasDerivAt_ite_gt ?_ (hg b ⟨hab.le, le_rfl⟩).hasDerivAt.hasDerivWithinAt
      (by simp [Pb])).congr_of_eventuallyEq hGb
    simpa [Pb] using (hPb b).hasDerivWithinAt (s := Ici b)
  have hdGa : deriv G =ᶠ[𝓝 a] fun x => if x < a then deriv g a + ka * (x - a) else deriv g x := by
    filter_upwards [Iio_mem_nhds hab] with y hy
    rcases lt_trichotomy y a with hy' | hy' | hy'
    · simp only [hy', ite_true]; exact ((hPa y).congr_of_eventuallyEq (hlt y hy')).deriv
    · rw [hy']; simp only [lt_irrefl, ite_false]; exact hDa.deriv
    · simp only [not_lt.mpr hy'.le, ite_false]; exact (hIoo y ⟨hy', hy⟩).deriv_eq
  have hdGb : deriv G =ᶠ[𝓝 b] fun x => if b < x then deriv g b + kb * (x - b) else deriv g x := by
    filter_upwards [Ioi_mem_nhds hab] with y hy
    rcases lt_trichotomy y b with hy' | hy' | hy'
    · simp only [not_lt.mpr hy'.le, ite_false]; exact (hIoo y ⟨hy, hy'⟩).deriv_eq
    · rw [hy']; simp only [lt_irrefl, ite_false]; exact hDb.deriv
    · simp only [hy', ite_true]; exact ((hPb y).congr_of_eventuallyEq (hgt y hy')).deriv
  have hdiff (y : ℝ) : DifferentiableAt ℝ G y := by
    rcases lt_or_ge y a with h | h
    · exact (hPa y).differentiableAt.congr_of_eventuallyEq (hlt y h)
    rcases lt_or_ge b y with h' | h'
    · exact (hPb y).differentiableAt.congr_of_eventuallyEq (hgt y h')
    rcases h.lt_or_eq with h | h
    · rcases h'.lt_or_eq with h' | h'
      · exact (hg y ⟨h.le, h'.le⟩).congr_of_eventuallyEq (hIoo y ⟨h, h'⟩)
      · rw [h']; exact hDb.differentiableAt
    · rw [← h]; exact hDa.differentiableAt
  refine ⟨G, hEq, hIoo, fun _ _ => Eventually.of_forall hdiff, hDa.deriv, hDb.deriv, ?_, ?_⟩
  · refine (hasDerivAt_ite_lt ?_ hga.hasDerivAt.hasDerivWithinAt (by simp)).congr_of_eventuallyEq
      hdGa
    simpa using (hlin (deriv g a) ka a a).hasDerivWithinAt (s := Iic a)
  · refine (hasDerivAt_ite_gt ?_ hgb.hasDerivAt.hasDerivWithinAt (by simp)).congr_of_eventuallyEq
      hdGb
    simpa using (hlin (deriv g b) kb b b).hasDerivWithinAt (s := Ici b)

/-- A Sturm–Liouville solution on `[a, b]` (with `p` differentiable and nonzero on `[a, b]`)
agrees on `[a, b]` with a solution that is differentiable near every point of `[a, b]` and
has the same derivatives at `a` and `b`. -/
theorem exists_regular_sturmLiouville_solution {p q ρ u : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hp : ∀ x ∈ Icc a b, DifferentiableAt ℝ p x) (hp0 : ∀ x ∈ Icc a b, p x ≠ 0)
    (hu : IsSturmLiouvilleSolutionOn p q ρ lam u (Icc a b)) :
    ∃ v : ℝ → ℝ, EqOn v u (Icc a b) ∧ deriv v a = deriv u a ∧ deriv v b = deriv u b ∧
      ∀ x ∈ Icc a b, (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y) ∧
        HasDerivAt (fun y => p y * deriv v y) ((q x - lam * ρ x) * v x) x := by
  have hd (x : ℝ) (hx : x ∈ Icc a b) : DifferentiableAt ℝ (deriv u) x := by
    have h := (hu x hx).2.differentiableAt.div (hp x hx) (hp0 x hx)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(hp x hx).continuousAt.eventually_ne (hp0 x hx)] with y hy
    exact (mul_div_cancel_left₀ _ hy).symm
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨v, hEq, hIoo, hdiff, hda, hdb, hka, hkb⟩ :=
    exists_extension_of_differentiableAt_deriv hab (fun x hx => (hu x hx).1) (hd a ha) (hd b hb)
  have hend (x : ℝ) (hx : x ∈ Icc a b) (hdx : deriv v x = deriv u x)
      (hkx : HasDerivAt (deriv v) (deriv (deriv u) x) x) :
      HasDerivAt (fun y => p y * deriv v y) ((q x - lam * ρ x) * v x) x := by
    have h1 := (hp x hx).hasDerivAt.mul (hd x hx).hasDerivAt
    have h2 := (hp x hx).hasDerivAt.mul hkx
    rw [hEq hx, (hu x hx).2.unique h1, ← hdx]
    exact h2
  refine ⟨v, hEq, hda, hdb, fun x hx => ⟨hdiff x hx, ?_⟩⟩
  rcases hx.1.lt_or_eq with hax | hax
  · rcases hx.2.lt_or_eq with hxb | hxb
    · have he := (hIoo x ⟨hax, hxb⟩).deriv
      rw [hEq hx]
      exact (hu x hx).2.congr_of_eventuallyEq (he.mono fun y hy => by dsimp only; rw [hy])
    · rw [hxb] at hx ⊢
      exact hend b hx hdb hkb
  · rw [← hax] at hx ⊢
    exact hend a hx hda hka

/-- The inverse Liouville transformation: if `v` is differentiable near `T x₀` and `v'` is
differentiable at `T x₀`, then `u = (v ∘ T)/M`, `M = (pρ)^{1/4}`, is differentiable near `x₀`
and `p u'` is differentiable at `x₀`. -/
theorem liouville_inverse_differentiableAt {p ρ T v : ℝ → ℝ} (hp : ContDiff ℝ 2 p)
    (hρ : ContDiff ℝ 2 ρ) (hpos : ∀ x, 0 < p x ∧ 0 < ρ x)
    (hT : ∀ x, HasDerivAt T (Real.sqrt (ρ x / p x)) x) {x₀ : ℝ}
    (hv : ∀ᶠ s in 𝓝 (T x₀), DifferentiableAt ℝ v s) (hv' : DifferentiableAt ℝ (deriv v) (T x₀)) :
    (∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ (fun x => v (T x) / (p x * ρ x) ^ (1 / 4 : ℝ)) y) ∧
      DifferentiableAt ℝ
        (fun y => p y * deriv (fun x => v (T x) / (p x * ρ x) ^ (1 / 4 : ℝ)) y) x₀ := by
  let M : ℝ → ℝ := fun x => (p x * ρ x) ^ (1 / 4 : ℝ)
  let D : ℝ → ℝ := fun x => Real.sqrt (ρ x / p x)
  have hM : ContDiff ℝ 2 M :=
    (hp.mul hρ).rpow_const_of_ne (fun x => (mul_pos (hpos x).1 (hpos x).2).ne')
  have hM0 (x : ℝ) : M x ≠ 0 := (Real.rpow_pos_of_pos (mul_pos (hpos x).1 (hpos x).2) _).ne'
  have hD : ContDiff ℝ 1 D :=
    ((hρ.of_le (by norm_num)).div (hp.of_le (by norm_num)) (fun x => (hpos x).1.ne')).sqrt
      (fun x => (div_pos (hpos x).2 (hpos x).1).ne')
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun x => (hT x).continuousAt
  have hev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ v (T y) := hTc.continuousAt.tendsto.eventually hv
  have hud {y : ℝ} (h : DifferentiableAt ℝ v (T y)) :
      HasDerivAt (fun x => v (T x) / M x)
        ((deriv v (T y) * D y * M y - v (T y) * deriv M y) / M y ^ 2) y :=
    (h.hasDerivAt.comp y (hT y)).div ((hM.differentiable (by norm_num)) y).hasDerivAt (hM0 y)
  refine ⟨hev.mono fun y hy => (hud hy).differentiableAt, ?_⟩
  have hM1 : ContDiff ℝ 1 (deriv M) := hM.iterate_deriv' 1 1
  have h : DifferentiableAt ℝ (fun y => p y *
      ((deriv v (T y) * D y * M y - v (T y) * deriv M y) / M y ^ 2)) x₀ := by
    refine ((hp.differentiable (by norm_num)) x₀).mul (DifferentiableAt.div ?_ ?_
      (pow_ne_zero 2 (hM0 x₀)))
    · exact (((hv'.comp x₀ (hT x₀).differentiableAt).mul
        ((hD.differentiable one_ne_zero) x₀)).mul ((hM.differentiable (by norm_num)) x₀)).sub
        (((hev.self_of_nhds).comp x₀ (hT x₀).differentiableAt).mul
          ((hM1.differentiable one_ne_zero) x₀))
    · exact ((hM.differentiable (by norm_num)) x₀).pow 2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hev] with y hy
  rw [(hud hy).deriv]

/-- Forward Liouville transformation of a Sturm–Liouville solution on `[a, b]`. -/
theorem liouville_solution_forward {p q ρ T X qhat u : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hp : ContDiff ℝ 2 p) (hρ : ContDiff ℝ 2 ρ) (hpos : ∀ x, 0 < p x ∧ 0 < ρ x)
    (hT : ∀ x, HasDerivAt T (Real.sqrt (ρ x / p x)) x) (hX : ∀ x, X (T x) = x)
    (hqhat : ∀ t ∈ Icc (T a) (T b), qhat t = q (X t) / ρ (X t) +
      ((p (X t) * ρ (X t)) ^ (1 / 4 : ℝ))⁻¹ *
        iteratedDeriv 2 (fun s => (p (X s) * ρ (X s)) ^ (1 / 4 : ℝ)) t)
    (hu : IsSturmLiouvilleSolutionOn p q ρ lam u (Icc a b)) :
    ∃ w : ℝ → ℝ, (∀ x ∈ Icc a b, w (T x) = u x * (p x * ρ x) ^ (1 / 4 : ℝ)) ∧
      (∀ x ∈ ({a, b} : Set ℝ), deriv w (T x) = (deriv u x * (p x * ρ x) ^ (1 / 4 : ℝ) +
        u x * deriv (fun y => (p y * ρ y) ^ (1 / 4 : ℝ)) x) * (Real.sqrt (ρ x / p x))⁻¹) ∧
      IsSturmLiouvilleSolutionOn (fun _ => 1) qhat (fun _ => 1) lam w (Icc (T a) (T b)) := by
  obtain ⟨v, hvEq, hva, hvb, hv⟩ := exists_regular_sturmLiouville_solution hab
    (fun x _ => hp.differentiable (by norm_num) x) (fun x _ => (hpos x).1.ne') hu
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  refine ⟨fun t => v (X t) * (p (X t) * ρ (X t)) ^ (1 / 4 : ℝ), fun x hx => ?_, ?_, ?_⟩
  · simp only [hX, hvEq hx]
  · intro x hx
    have hx' : x ∈ Icc a b := by rcases hx with rfl | rfl <;> assumption
    have h := (liouville_transfer_at hp hρ hpos hT hX (hv x hx').1 (hv x hx').2).1
    rw [h.deriv, hvEq hx']
    rcases hx with rfl | rfl
    · rw [hva]
    · rw [hvb]
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab.le
      (continuous_iff_continuousAt.2 fun x => (hT x).continuousAt).continuousOn ht
    obtain ⟨hw1, W, hW, hrel⟩ := liouville_transfer_at hp hρ hpos hT hX (hv x hx).1 (hv x hx).2
    refine ⟨hw1.differentiableAt, ?_⟩
    simp only [one_mul, mul_one]
    refine hW.congr_deriv ?_
    rw [hqhat (T x) ht]
    simp only [hX] at hrel ⊢
    have hs := (liouville_scale (hpos x).1 (hpos x).2).1
    have hM0 : (p x * ρ x) ^ (1 / 4 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos (hpos x).1 (hpos x).2) _).ne'
    have hρ0 := (hpos x).2.ne'
    apply mul_left_cancel₀ hM0
    linear_combination hrel - (v x * (p x * ρ x) ^ (1 / 4 : ℝ) *
        iteratedDeriv 2 (fun t => (p (X t) * ρ (X t)) ^ (1 / 4 : ℝ)) (T x)) * mul_inv_cancel₀ hM0 -
      (q x * v x * (Real.sqrt (ρ x / p x))⁻¹) * mul_inv_cancel₀ hρ0 -
      (lam * v x - q x * (ρ x)⁻¹ * v x) * hs

/-- Inverse Liouville transformation of a solution of the normal form on `[T a, T b]`. -/
theorem liouville_solution_backward {p q ρ T X qhat w : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hp : ContDiff ℝ 2 p) (hρ : ContDiff ℝ 2 ρ) (hpos : ∀ x, 0 < p x ∧ 0 < ρ x)
    (hT : ∀ x, HasDerivAt T (Real.sqrt (ρ x / p x)) x) (hX : ∀ x, X (T x) = x)
    (hqhat : ∀ t ∈ Icc (T a) (T b), qhat t = q (X t) / ρ (X t) +
      ((p (X t) * ρ (X t)) ^ (1 / 4 : ℝ))⁻¹ *
        iteratedDeriv 2 (fun s => (p (X s) * ρ (X s)) ^ (1 / 4 : ℝ)) t)
    (hw : IsSturmLiouvilleSolutionOn (fun _ => 1) qhat (fun _ => 1) lam w (Icc (T a) (T b))) :
    ∃ u : ℝ → ℝ, (∀ x ∈ Icc a b, w (T x) = u x * (p x * ρ x) ^ (1 / 4 : ℝ)) ∧
      (∀ x ∈ ({a, b} : Set ℝ), deriv w (T x) = (deriv u x * (p x * ρ x) ^ (1 / 4 : ℝ) +
        u x * deriv (fun y => (p y * ρ y) ^ (1 / 4 : ℝ)) x) * (Real.sqrt (ρ x / p x))⁻¹) ∧
      IsSturmLiouvilleSolutionOn p q ρ lam u (Icc a b) := by
  obtain ⟨hmono, -, hev⟩ := liouville_inverse hp hρ hpos hT hX
  obtain ⟨v, hvEq, hva, hvb, hv⟩ := exists_regular_sturmLiouville_solution (hmono hab)
    (fun _ _ => differentiableAt_const _) (fun _ _ => one_ne_zero) hw
  have hM0 (x : ℝ) : (p x * ρ x) ^ (1 / 4 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (hpos x).1 (hpos x).2) _).ne'
  have hTI {x : ℝ} (hx : x ∈ Icc a b) : T x ∈ Icc (T a) (T b) :=
    ⟨hmono.monotone hx.1, hmono.monotone hx.2⟩
  let u : ℝ → ℝ := fun x => v (T x) / (p x * ρ x) ^ (1 / 4 : ℝ)
  have key (x : ℝ) (hx : x ∈ Icc a b) : DifferentiableAt ℝ u x ∧
      HasDerivAt (fun y => p y * deriv u y) ((q x - lam * ρ x) * u x) x ∧
      deriv v (T x) = (deriv u x * (p x * ρ x) ^ (1 / 4 : ℝ) +
        u x * deriv (fun y => (p y * ρ y) ^ (1 / 4 : ℝ)) x) * (Real.sqrt (ρ x / p x))⁻¹ := by
    have hv2 : HasDerivAt (deriv v) ((qhat (T x) - lam) * v (T x)) (T x) := by
      simpa only [one_mul, mul_one] using (hv _ (hTI hx)).2
    obtain ⟨hu1, hu2⟩ := liouville_inverse_differentiableAt hp hρ hpos hT (hv _ (hTI hx)).1
      hv2.differentiableAt
    obtain ⟨hB1, W, hW, hrel⟩ := liouville_transfer_at hp hρ hpos hT hX hu1 hu2.hasDerivAt
    have heq : v =ᶠ[𝓝 (T x)] fun t => u (X t) * (p (X t) * ρ (X t)) ^ (1 / 4 : ℝ) := by
      filter_upwards [hev x] with s hs
      simp only [u, hs, div_mul_cancel₀ _ (hM0 _)]
    have hWv : W = (qhat (T x) - lam) * v (T x) :=
      (hW.congr_of_eventuallyEq heq.deriv).unique hv2
    refine ⟨hu1.self_of_nhds, hu2.hasDerivAt.congr_deriv ?_,
      (hB1.congr_of_eventuallyEq heq).deriv⟩
    rw [hWv, hqhat (T x) (hTI hx)] at hrel
    simp only [hX] at hrel
    have hs := (liouville_scale (hpos x).1 (hpos x).2).1
    have hρ0 := (hpos x).2.ne'
    have hD0 : (Real.sqrt (ρ x / p x))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.2 (div_pos (hpos x).2 (hpos x).1)).ne'
    have hvu : v (T x) = u x * (p x * ρ x) ^ (1 / 4 : ℝ) := by
      simp only [u, div_mul_cancel₀ _ (hM0 x)]
    rw [div_mul_cancel₀ _ (hM0 x)] at hrel
    apply mul_right_cancel₀ hD0
    linear_combination -hrel + (iteratedDeriv 2 (fun t => (p (X t) * ρ (X t)) ^ (1 / 4 : ℝ)) (T x) *
        v (T x)) * mul_inv_cancel₀ (hM0 x) +
      (q x * u x * (Real.sqrt (ρ x / p x))⁻¹) * mul_inv_cancel₀ hρ0 +
      ((q x * (ρ x)⁻¹ - lam) * (p x * ρ x) ^ (1 / 4 : ℝ)) * hvu -
      (q x * (ρ x)⁻¹ * u x - lam * u x) * hs
  refine ⟨u, fun x hx => ?_, fun x hx => ?_, fun x hx => ⟨(key x hx).1, (key x hx).2.1⟩⟩
  · rw [← hvEq (hTI hx)]
    simp only [u, div_mul_cancel₀ _ (hM0 x)]
  · have hx' : x ∈ Icc a b := by rcases hx with rfl | rfl <;> simp [hab.le]
    rw [← (key x hx').2.2]
    rcases hx with rfl | rfl
    · exact hva.symm
    · exact hvb.symm

/-- The boundary forms before and after the Liouville transformation agree. -/
theorem liouville_boundary_identity (α α' M M' D U U' : ℝ) (hM : M ≠ 0) (hD : D ≠ 0) :
    (α / M - α' * M' / M ^ 2) * (U * M) + α' * D / M * ((U' * M + U * M') * D⁻¹) =
      α * U + α' * U' := by
  field_simp
  ring

/-- The Liouville variable `T x = ∫_a^x √(ρ/p)` has derivative `√(ρ/p)` and vanishes at `a`. -/
theorem liouville_variable {p ρ T : ℝ → ℝ} {a : ℝ} (hp : Continuous p) (hρ : Continuous ρ)
    (hpos : ∀ x, 0 < p x ∧ 0 < ρ x) (hT : ∀ x, T x = ∫ s in a..x, Real.sqrt (ρ s / p s)) :
    (∀ x, HasDerivAt T (Real.sqrt (ρ x / p x)) x) ∧ T a = 0 := by
  have hc : Continuous fun x => Real.sqrt (ρ x / p x) :=
    (hρ.div hp fun x => (hpos x).1.ne').sqrt
  have hTe : T = fun x => ∫ s in a..x, Real.sqrt (ρ s / p s) := funext hT
  refine ⟨fun x => ?_, by rw [hT, intervalIntegral.integral_same]⟩
  rw [hTe]
  exact (hc.integral_hasStrictDerivAt a x).hasDerivAt

-- stronger than DLMF: the continuity of `q` is not needed.
/-- DLMF §1.13(viii), eigenvalues and unmixed boundary conditions: under the Liouville
transformation (with `p, ρ` of class `C²`, `p, ρ > 0` on `[a, b]`,
`T(x) = ∫_a^x √(ρ/p)`, `c = T(b)`, `m = (pρ)^{1/4}`, and `q̂` as in 1.13.31), the regular system
1.13.26–1.13.27 and the normal form 1.13.29 on `[0, c]` with the unmixed boundary conditions
`γ w(0) + γ' w'(0) = 0`, `δ w(c) + δ' w'(c) = 0`, where
`γ = α/m(a) - α' m'(a)/m(a)²`, `γ' = α' √(ρ(a)/p(a))/m(a)` and similarly at `b`, have the same
eigenvalues. The coefficients are taken `C²` and positive on all of `ℝ` (any `C²` positive
data on `[a, b]` extend so), so that the two-sided derivatives at `a`, `b` used by
`IsRegularSturmLiouvilleEigenvalue` and `X = T⁻¹` near `0` and `c` are meaningful. Stronger
than DLMF, which assumes `q` continuous on `[a, b]`. -/
@[dlmf 1.13.viii]
theorem liouville_eigenvalues_unmixed' {p q ρ T X qhat : ℝ → ℝ} {a b α α' β β' : ℝ}
    (hab : a < b) (hp : ContDiff ℝ 2 p) (hρ : ContDiff ℝ 2 ρ)
    (hpos : ∀ x, 0 < p x ∧ 0 < ρ x)
    (hα : α ≠ 0 ∨ α' ≠ 0) (hβ : β ≠ 0 ∨ β' ≠ 0)
    (hT : ∀ x, T x = ∫ s in a..x, Real.sqrt (ρ s / p s))
    (hX : ∀ x, X (T x) = x)
    (hqhat : ∀ t ∈ Icc 0 (T b), qhat t = q (X t) / ρ (X t) +
      ((p (X t) * ρ (X t)) ^ (1 / 4 : ℝ))⁻¹ *
        iteratedDeriv 2 (fun s => (p (X s) * ρ (X s)) ^ (1 / 4 : ℝ)) t) (lam : ℝ) :
    let m : ℝ → ℝ := fun x => (p x * ρ x) ^ (1 / 4 : ℝ)
    IsRegularSturmLiouvilleEigenvalue p q ρ a b α α' β β' lam ↔
      IsRegularSturmLiouvilleEigenvalue (fun _ => 1) qhat (fun _ => 1) 0 (T b)
        (α / m a - α' * deriv m a / m a ^ 2) (α' * Real.sqrt (ρ a / p a) / m a)
        (β / m b - β' * deriv m b / m b ^ 2) (β' * Real.sqrt (ρ b / p b) / m b) lam := by
  intro m
  obtain ⟨hTd, hTa⟩ := liouville_variable hp.continuous hρ.continuous hpos hT
  obtain ⟨hmono, -, -⟩ := liouville_inverse hp hρ hpos hTd hX
  rw [← hTa] at hqhat ⊢
  have hM0 (x : ℝ) : m x ≠ 0 := (Real.rpow_pos_of_pos (mul_pos (hpos x).1 (hpos x).2) _).ne'
  have hD0 (x : ℝ) : Real.sqrt (ρ x / p x) ≠ 0 :=
    (Real.sqrt_pos.2 (div_pos (hpos x).2 (hpos x).1)).ne'
  have hcoef {c c' : ℝ} (x : ℝ) (h : c ≠ 0 ∨ c' ≠ 0) :
      c / m x - c' * deriv m x / m x ^ 2 ≠ 0 ∨ c' * Real.sqrt (ρ x / p x) / m x ≠ 0 := by
    by_cases hc' : c' = 0
    · left; simpa [hc', hM0 x] using h.resolve_right (not_not.mpr hc')
    · right; exact div_ne_zero (mul_ne_zero hc' (hD0 x)) (hM0 x)
  have hpos1 : ∀ x ∈ Icc (T a) (T b), (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := fun _ _ => ⟨one_pos, one_pos⟩
  have hab' : a ∈ ({a, b} : Set ℝ) := Or.inl rfl
  have hbb : b ∈ ({a, b} : Set ℝ) := Or.inr rfl
  constructor
  · rintro ⟨-, -, -, -, u, ⟨x₀, hx₀, hux₀⟩, hu, hbc⟩
    obtain ⟨w, hrel, hder, hw⟩ :=
      liouville_solution_forward hab hp hρ hpos hTd hX hqhat hu
    refine ⟨hmono hab, hpos1, hcoef a hα, hcoef b hβ, w,
      ⟨T x₀, ⟨hmono.monotone hx₀.1, hmono.monotone hx₀.2⟩, ?_⟩, hw, ?_, ?_⟩
    · rw [hrel x₀ hx₀]; exact mul_ne_zero hux₀ (hM0 x₀)
    · rw [hrel a ⟨le_rfl, hab.le⟩, hder a hab', liouville_boundary_identity _ _ _ _ _ _ _
        (hM0 a) (hD0 a)]
      exact hbc.1
    · rw [hrel b ⟨hab.le, le_rfl⟩, hder b hbb, liouville_boundary_identity _ _ _ _ _ _ _
        (hM0 b) (hD0 b)]
      exact hbc.2
  · rintro ⟨-, -, -, -, w, ⟨t₀, ht₀, hwt₀⟩, hw, hbc⟩
    obtain ⟨u, hrel, hder, hu⟩ :=
      liouville_solution_backward hab hp hρ hpos hTd hX hqhat hw
    obtain ⟨x₀, hx₀, rfl⟩ := intermediate_value_Icc hab.le
      (continuous_iff_continuousAt.2 fun x => (hTd x).continuousAt).continuousOn ht₀
    refine ⟨hab, fun x _ => hpos x, hα, hβ, u, ⟨x₀, hx₀, ?_⟩, hu, ?_, ?_⟩
    · intro h0; apply hwt₀; rw [hrel x₀ hx₀, h0, zero_mul]
    · have h := hbc.1
      rw [hrel a ⟨le_rfl, hab.le⟩, hder a hab', liouville_boundary_identity _ _ _ _ _ _ _
        (hM0 a) (hD0 a)] at h
      exact h
    · have h := hbc.2
      rw [hrel b ⟨hab.le, le_rfl⟩, hder b hbb, liouville_boundary_identity _ _ _ _ _ _ _
        (hM0 b) (hD0 b)] at h
      exact h

/-- DLMF §1.13(viii), eigenvalues and unmixed boundary conditions: under the Liouville
transformation (with `p, ρ` of class `C²`, `q` continuous, `p, ρ > 0` on `[a, b]`,
`T(x) = ∫_a^x √(ρ/p)`, `c = T(b)`, `m = (pρ)^{1/4}`, and `q̂` as in 1.13.31), the regular system
1.13.26–1.13.27 and the normal form 1.13.29 on `[0, c]` with the unmixed boundary conditions
`γ w(0) + γ' w'(0) = 0`, `δ w(c) + δ' w'(c) = 0`, where
`γ = α/m(a) - α' m'(a)/m(a)²`, `γ' = α' √(ρ(a)/p(a))/m(a)` and similarly at `b`, have the same
eigenvalues. The coefficients are taken `C²` and positive on all of `ℝ` (any `C²` positive
data on `[a, b]` extend so), so that the two-sided derivatives at `a`, `b` used by
`IsRegularSturmLiouvilleEigenvalue` and `X = T⁻¹` near `0` and `c` are meaningful. -/
@[dlmf 1.13.viii]
theorem liouville_eigenvalues_unmixed {p q ρ T X qhat : ℝ → ℝ} {a b α α' β β' : ℝ}
    (hab : a < b) (hp : ContDiff ℝ 2 p) (hρ : ContDiff ℝ 2 ρ)
    (_hq : ContinuousOn q (Icc a b)) (hpos : ∀ x, 0 < p x ∧ 0 < ρ x)
    (hα : α ≠ 0 ∨ α' ≠ 0) (hβ : β ≠ 0 ∨ β' ≠ 0)
    (hT : ∀ x, T x = ∫ s in a..x, Real.sqrt (ρ s / p s))
    (hX : ∀ x, X (T x) = x)
    (hqhat : ∀ t ∈ Icc 0 (T b), qhat t = q (X t) / ρ (X t) +
      ((p (X t) * ρ (X t)) ^ (1 / 4 : ℝ))⁻¹ *
        iteratedDeriv 2 (fun s => (p (X s) * ρ (X s)) ^ (1 / 4 : ℝ)) t) (lam : ℝ) :
    let m : ℝ → ℝ := fun x => (p x * ρ x) ^ (1 / 4 : ℝ)
    IsRegularSturmLiouvilleEigenvalue p q ρ a b α α' β β' lam ↔
      IsRegularSturmLiouvilleEigenvalue (fun _ => 1) qhat (fun _ => 1) 0 (T b)
        (α / m a - α' * deriv m a / m a ^ 2) (α' * Real.sqrt (ρ a / p a) / m a)
        (β / m b - β' * deriv m b / m b ^ 2) (β' * Real.sqrt (ρ b / p b) / m b) lam :=
  liouville_eigenvalues_unmixed' hab hp hρ hpos hα hβ hT hX hqhat lam

-- stronger than DLMF: the continuity of `q` is not needed.
/-- DLMF §1.13(viii), eigenvalues and periodic boundary conditions: as in
`liouville_eigenvalues_unmixed`, the periodic system 1.13.26, 1.13.28 and the periodic normal
form on `[0, c]` have the same eigenvalues, provided `m = (pρ)^{1/4}`, `m'` and `ρ/p` take the
same values at `a` and `b` (needed for periodicity to be preserved; see the module docstring).
Stronger than DLMF, which assumes `q` continuous on `[a, b]`. -/
@[dlmf 1.13.viii]
theorem liouville_eigenvalues_periodic' {p q ρ T X qhat : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : ContDiff ℝ 2 p) (hρ : ContDiff ℝ 2 ρ)
    (hpos : ∀ x, 0 < p x ∧ 0 < ρ x)
    (hT : ∀ x, T x = ∫ s in a..x, Real.sqrt (ρ s / p s))
    (hX : ∀ x, X (T x) = x)
    (hqhat : ∀ t ∈ Icc 0 (T b), qhat t = q (X t) / ρ (X t) +
      ((p (X t) * ρ (X t)) ^ (1 / 4 : ℝ))⁻¹ *
        iteratedDeriv 2 (fun s => (p (X s) * ρ (X s)) ^ (1 / 4 : ℝ)) t)
    (hma : (p a * ρ a) ^ (1 / 4 : ℝ) = (p b * ρ b) ^ (1 / 4 : ℝ))
    (hma' : deriv (fun x => (p x * ρ x) ^ (1 / 4 : ℝ)) a =
      deriv (fun x => (p x * ρ x) ^ (1 / 4 : ℝ)) b)
    (hra : ρ a / p a = ρ b / p b) (lam : ℝ) :
    IsPeriodicSturmLiouvilleEigenvalue p q ρ a b lam ↔
      IsPeriodicSturmLiouvilleEigenvalue (fun _ => 1) qhat (fun _ => 1) 0 (T b) lam := by
  obtain ⟨hTd, hTa⟩ := liouville_variable hp.continuous hρ.continuous hpos hT
  obtain ⟨hmono, -, -⟩ := liouville_inverse hp hρ hpos hTd hX
  rw [← hTa] at hqhat ⊢
  have hM0 : (p b * ρ b) ^ (1 / 4 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (hpos b).1 (hpos b).2) _).ne'
  have hD0 : (Real.sqrt (ρ b / p b))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (div_pos (hpos b).2 (hpos b).1)).ne'
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  constructor
  · rintro ⟨-, -, u, ⟨x₀, hx₀, hux₀⟩, hu, hbc⟩
    obtain ⟨w, hrel, hder, hw⟩ :=
      liouville_solution_forward hab hp hρ hpos hTd hX hqhat hu
    refine ⟨hmono hab, fun _ _ => ⟨one_pos, one_pos⟩, w,
      ⟨T x₀, ⟨hmono.monotone hx₀.1, hmono.monotone hx₀.2⟩, ?_⟩, hw, ?_, ?_⟩
    · rw [hrel x₀ hx₀]
      exact mul_ne_zero hux₀ (Real.rpow_pos_of_pos (mul_pos (hpos x₀).1 (hpos x₀).2) _).ne'
    · rw [hrel a ha, hrel b hb, hbc.1, hma]
    · rw [hder a (Or.inl rfl), hder b (Or.inr rfl), hbc.1, hbc.2, hma, hma', hra]
  · rintro ⟨-, -, w, ⟨t₀, ht₀, hwt₀⟩, hw, hbc⟩
    obtain ⟨u, hrel, hder, hu⟩ :=
      liouville_solution_backward hab hp hρ hpos hTd hX hqhat hw
    obtain ⟨x₀, hx₀, rfl⟩ := intermediate_value_Icc hab.le
      (continuous_iff_continuousAt.2 fun x => (hTd x).continuousAt).continuousOn ht₀
    have h1 : u a = u b := by
      have h := hbc.1
      rw [hrel a ha, hrel b hb, hma] at h
      exact mul_right_cancel₀ hM0 h
    refine ⟨hab, fun x _ => hpos x, u, ⟨x₀, hx₀, ?_⟩, hu, h1, ?_⟩
    · intro h0; apply hwt₀; rw [hrel x₀ hx₀, h0, zero_mul]
    · have h := hbc.2
      rw [hder a (Or.inl rfl), hder b (Or.inr rfl), hma, hma', hra, h1] at h
      have h' := mul_right_cancel₀ hD0 h
      exact mul_right_cancel₀ hM0 (add_right_cancel h')

/-- DLMF §1.13(viii), eigenvalues and periodic boundary conditions: as in
`liouville_eigenvalues_unmixed`, the periodic system 1.13.26, 1.13.28 and the periodic normal
form on `[0, c]` have the same eigenvalues, provided `m = (pρ)^{1/4}`, `m'` and `ρ/p` take the
same values at `a` and `b` (needed for periodicity to be preserved; see the module docstring). -/
@[dlmf 1.13.viii]
theorem liouville_eigenvalues_periodic {p q ρ T X qhat : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : ContDiff ℝ 2 p) (hρ : ContDiff ℝ 2 ρ)
    (_hq : ContinuousOn q (Icc a b)) (hpos : ∀ x, 0 < p x ∧ 0 < ρ x)
    (hT : ∀ x, T x = ∫ s in a..x, Real.sqrt (ρ s / p s))
    (hX : ∀ x, X (T x) = x)
    (hqhat : ∀ t ∈ Icc 0 (T b), qhat t = q (X t) / ρ (X t) +
      ((p (X t) * ρ (X t)) ^ (1 / 4 : ℝ))⁻¹ *
        iteratedDeriv 2 (fun s => (p (X s) * ρ (X s)) ^ (1 / 4 : ℝ)) t)
    (hma : (p a * ρ a) ^ (1 / 4 : ℝ) = (p b * ρ b) ^ (1 / 4 : ℝ))
    (hma' : deriv (fun x => (p x * ρ x) ^ (1 / 4 : ℝ)) a =
      deriv (fun x => (p x * ρ x) ^ (1 / 4 : ℝ)) b)
    (hra : ρ a / p a = ρ b / p b) (lam : ℝ) :
    IsPeriodicSturmLiouvilleEigenvalue p q ρ a b lam ↔
      IsPeriodicSturmLiouvilleEigenvalue (fun _ => 1) qhat (fun _ => 1) 0 (T b) lam :=
  liouville_eigenvalues_periodic' hab hp hρ hpos hT hX hqhat hma hma' hra lam

/-! ## Solutions and `L²` estimates for `-w'' + q w = z w` (used for DLMF §1.18(ix))

Two solutions with nonzero Wronskian near a regular point, from the Liouville–Green
construction of `DLMFMathlib`, and the variation-of-constants `L²` estimate behind Weyl's
alternative. -/

section WeylHelpers

open MeasureTheory

/-- A Liouville–Green solution `w = e^{-kx}(1 + ε)` of `w'' = (q(min x c) - z) w` on `(a, b)`,
with `|ε| ≤ (b - x) G / k` and `|ε'| ≤ 2 (b - x) G` on `(c, b)`, `G = |q(c) - z - k²|`. -/
theorem exists_schrodinger_lg_solution {q : ℝ → ℝ} {a b c k : ℝ} (hac : a < c)
    (hq : ContinuousOn q (Ioc a c)) (z : ℂ) (hk : 0 < k) :
    ∃ ε ε' w' : ℝ → ℂ, ∀ x ∈ Ioo a b,
      HasDerivAt ε (ε' x) x ∧
      HasDerivAt (fun y : ℝ => Complex.exp (-(k : ℂ) * y) * (1 + ε y)) (w' x) x ∧
      HasDerivAt w' (((q (min x c) : ℂ) - z) * (Complex.exp (-(k : ℂ) * x) * (1 + ε x))) x ∧
      (c < x → (b - x) * ‖(q c : ℂ) - z - (k : ℂ) ^ 2‖ ≤ 2 * k →
        ‖ε x‖ ≤ (b - x) * ‖(q c : ℂ) - z - (k : ℂ) ^ 2‖ / k ∧
        ‖ε' x‖ ≤ 2 * ((b - x) * ‖(q c : ℂ) - z - (k : ℂ) ^ 2‖)) := by
  set g : ℝ → ℂ := fun x => (q (min x c) : ℂ) - z - (k : ℂ) ^ 2
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℂ, E = fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ)) := ⟨_, rfl⟩
  have hmin : ∀ x, a < x → min x c ∈ Ioc a c := fun x hx => ⟨lt_min hx hac, min_le_right _ _⟩
  have hgc : ContinuousOn g (Ioi a) := by
    have : ContinuousOn (fun x => q (min x c)) (Ioi a) :=
      hq.comp (continuous_id.min continuous_const).continuousOn fun x hx => hmin x hx
    exact ((Complex.continuous_ofReal.comp_continuousOn this).sub continuousOn_const).sub
      continuousOn_const
  have hEd (x : ℝ) : HasDerivAt E (-((k : ℂ) * ((1 : ℂ) ^ 2)⁻¹ * E x)) x := by
    have h := ((hasDerivAt_id x).ofReal_comp.const_mul (-(k : ℂ))).cexp
    subst hE
    simp only [id, Complex.ofReal_one, mul_one] at h
    convert h using 1
    simp only [one_pow, inv_one, mul_one]
    ring_nf
  have hEn (x : ℝ) : ‖E x‖ = Real.exp (-k * x) := by
    simp only [hE, Complex.norm_exp]
    congr 1
    simp
  have hEsq (x t : ℝ) : E t ^ 2 / E x ^ 2 = (Real.exp (-2 * k * (t - x)) : ℂ) := by
    simp only [hE, ← Complex.exp_nat_mul, ← Complex.exp_sub, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  obtain ⟨ε, ε', w', h⟩ := LiouvilleGreen.Interval.exists_solution_of_kernel_bound (𝕜 := ℂ)
    (a := a) (b := b) (κ := 1 / (2 * k)) (k := (k : ℂ)) (A := fun _ => 1) (A' := fun _ => 0)
    (A'' := fun _ => 0) (E := E) (g := g) (by exact_mod_cast hk.ne') (by positivity)
    (fun _ _ => one_ne_zero) (fun x _ => hasDerivAt_const x _) (fun x _ => hasDerivAt_const x _)
    continuousOn_const (hgc.mono fun x hx => hx.1)
    (fun x _ => by rw [hE]; exact Complex.exp_ne_zero _)
    (fun x _ => hEd x)
    (fun x t _ ht => by rw [hEn, hEn]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1]))
    (fun x t _ ht => by
      rw [hEsq, norm_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        show (2 * (k : ℂ)) = ((2 * k : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 * k by linarith),
        Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 - Real.exp (-2 * k * (t - x)) by
          rw [sub_nonneg]; exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))]
      gcongr
      linarith [Real.exp_pos (-2 * k * (t - x))])
    (fun c' hc' => by
      refine (ContinuousOn.integrableOn_Icc (μ := volume) ?_).mono_set Ioo_subset_Icc_self
      exact (continuousOn_const.mul continuousOn_const).sub
        ((hgc.mono fun x (hx : x ∈ Icc c' b) => lt_of_lt_of_le hc'.1 hx.1).mul
          continuousOn_const) |>.norm)
  refine ⟨ε, ε', w', fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h x hx
  subst hE
  refine ⟨h1, by simpa only [one_mul] using h2, ?_, fun hcx hsmall => ?_⟩
  · convert h3 using 2
    · simp only [g, one_pow, inv_one, mul_one]
      ring
    · beta_reduce
      ring
  · have hV : ∫ t in Ioo x b, ‖(1 : ℂ) * 0 - g t * 1 ^ 2‖ =
        (b - x) * ‖(q c : ℂ) - z - (k : ℂ) ^ 2‖ := by
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => ‖(q c : ℂ) - z - (k : ℂ) ^ 2‖)
        (fun t ht => by
          simp only [g, min_eq_right (hcx.trans ht.1).le, mul_zero, one_pow, mul_one, zero_sub,
            norm_neg]), setIntegral_const,
        Real.volume_real_Ioo_of_le hx.2.le, smul_eq_mul]
    rw [hV] at h4 h5
    set V := (b - x) * ‖(q c : ℂ) - z - (k : ℂ) ^ 2‖
    have hV0 : 0 ≤ V := mul_nonneg (by linarith [hx.2]) (norm_nonneg _)
    have hκV : |1 / (2 * k) * V| ≤ 1 := by
      rw [abs_of_nonneg (by have := hk.le; positivity), div_mul_eq_mul_div, one_mul,
        div_le_one (by positivity)]
      exact hsmall
    have he := Real.abs_exp_sub_one_le hκV
    have hκV0 : 0 ≤ 1 / (2 * k) * V := by have := hk.le; positivity
    rw [abs_of_nonneg hκV0, abs_of_nonneg (by
      linarith [Real.add_one_le_exp (1 / (2 * k) * V)])] at he
    simp only [one_pow, one_mul] at h5
    constructor
    · refine h4.trans (he.trans (le_of_eq ?_))
      field_simp
    · refine h5.trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ 2 * (1 / (2 * k) * V) := he
        _ = _ := by ring

/-- The derivative of `e^{-kx}(1 + ε)`. -/
theorem lg_deriv_eq {k : ℝ} {ε ε' w' : ℝ → ℂ} {x : ℝ} (hε : HasDerivAt ε (ε' x) x)
    (hw : HasDerivAt (fun y : ℝ => Complex.exp (-(k : ℂ) * y) * (1 + ε y)) (w' x) x) :
    w' x = Complex.exp (-(k : ℂ) * x) * (-(k : ℂ) * (1 + ε x) + ε' x) := by
  have h := (((hasDerivAt_id x).ofReal_comp.const_mul (-(k : ℂ))).cexp).mul
    ((hasDerivAt_const x (1 : ℂ)).add hε)
  simp only [id, Complex.ofReal_one, mul_one, zero_add, Pi.add_apply] at h
  rw [hw.unique h]
  ring

/-- The Wronskian `u v' - u' v` of two solutions of `w'' = Q w` is constant. -/
theorem wronskian_eq_of_ode {Q u v u' v' : ℝ → ℂ} {S : Set ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hS : Icc x y ⊆ S) (hu : ∀ t ∈ S, HasDerivAt u (u' t) t ∧ HasDerivAt u' (Q t * u t) t)
    (hv : ∀ t ∈ S, HasDerivAt v (v' t) t ∧ HasDerivAt v' (Q t * v t) t) :
    u x * v' x - u' x * v x = u y * v' y - u' y * v y := by
  have hd : ∀ t ∈ S, HasDerivAt (fun s => u s * v' s - u' s * v s) 0 t := by
    intro t ht
    have := ((hu t ht).1.mul (hv t ht).2).sub ((hu t ht).2.mul (hv t ht).1)
    convert this using 1
    ring
  exact (constant_of_has_deriv_right_zero (f := fun s => u s * v' s - u' s * v s)
    (fun t ht => (hd t (hS ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (hS (Ico_subset_Icc_self ht))).hasDerivWithinAt) y ⟨hxy, le_rfl⟩).symm

/-- Two solutions of `w'' = (q(min x c) - z) w` on `(a, b)`, `b > c`, with nonzero Wronskian. -/
theorem exists_schrodinger_fundamental {q : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hq : ContinuousOn q (Ioc a c)) (z : ℂ) :
    ∃ b, c < b ∧ ∃ u v u' v' : ℝ → ℂ,
      (∀ t ∈ Ioo a b, HasDerivAt u (u' t) t ∧ HasDerivAt u' (((q (min t c) : ℂ) - z) * u t) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt v (v' t) t ∧ HasDerivAt v' (((q (min t c) : ℂ) - z) * v t) t) ∧
      u c * v' c - u' c * v c ≠ 0 := by
  set G := ‖(q c : ℂ) - z‖ + 4
  have hG : 0 < G := by positivity
  set η := 1 / (20 * (G + 1))
  have hη : 0 < η := by positivity
  have hηG : η * G ≤ 1 / 20 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨ε1, ε1', w1, h1⟩ := exists_schrodinger_lg_solution (b := c + η) hac hq z one_pos
  obtain ⟨ε2, ε2', w2, h2⟩ := exists_schrodinger_lg_solution (b := c + η) hac hq z two_pos
  refine ⟨c + η, by linarith, _, _, w1, w2, fun t ht => ⟨(h1 t ht).2.1, (h1 t ht).2.2.1⟩,
    fun t ht => ⟨(h2 t ht).2.1, (h2 t ht).2.2.1⟩, ?_⟩
  obtain ⟨x, hxdef⟩ : ∃ x, x = c + η / 2 := ⟨_, rfl⟩
  have hx : x ∈ Ioo a (c + η) := ⟨by linarith, by linarith⟩
  rw [wronskian_eq_of_ode (S := Ioo a (c + η)) (y := x) (by linarith)
    (fun t ht => ⟨by linarith [ht.1], ht.2.trans_lt (by linarith)⟩)
    (fun t ht => ⟨(h1 t ht).2.1, (h1 t ht).2.2.1⟩) (fun t ht => ⟨(h2 t ht).2.1, (h2 t ht).2.2.1⟩),
    lg_deriv_eq (h1 x hx).1 (h1 x hx).2.1, lg_deriv_eq (h2 x hx).1 (h2 x hx).2.1]
  have hcx : c < x := by linarith
  have hbx : c + η - x = η / 2 := by rw [hxdef]; ring
  have hG1 : ‖(q c : ℂ) - z - ((1 : ℝ) : ℂ) ^ 2‖ ≤ G := by
    refine (norm_sub_le _ _).trans ?_; simp [G]
  have hG2 : ‖(q c : ℂ) - z - ((2 : ℝ) : ℂ) ^ 2‖ ≤ G := by
    refine (norm_sub_le _ _).trans ?_; norm_num [G]
  have hs1 : (c + η - x) * ‖(q c : ℂ) - z - ((1 : ℝ) : ℂ) ^ 2‖ ≤ 1 / 40 := by
    rw [hbx]; nlinarith [norm_nonneg ((q c : ℂ) - z - ((1 : ℝ) : ℂ) ^ 2)]
  have hs2 : (c + η - x) * ‖(q c : ℂ) - z - ((2 : ℝ) : ℂ) ^ 2‖ ≤ 1 / 40 := by
    rw [hbx]; nlinarith [norm_nonneg ((q c : ℂ) - z - ((2 : ℝ) : ℂ) ^ 2)]
  obtain ⟨he1, hd1⟩ := (h1 x hx).2.2.2 hcx (by linarith)
  obtain ⟨he2, hd2⟩ := (h2 x hx).2.2.2 hcx (by linarith)
  have he1' : ‖ε1 x‖ ≤ 1 / 40 := he1.trans (by rw [div_one]; exact hs1)
  have he2' : ‖ε2 x‖ ≤ 1 / 40 := he2.trans (by rw [div_le_iff₀ two_pos]; linarith)
  have hB : ∀ e : ℂ, ‖e‖ ≤ 1 / 40 → 39 / 40 ≤ ‖1 + e‖ ∧ ‖1 + e‖ ≤ 41 / 40 := fun e he =>
    ⟨by have := norm_sub_norm_le (1 : ℂ) (-e); simp only [norm_one, norm_neg,
      sub_neg_eq_add] at this; linarith,
     by have := norm_add_le (1 : ℂ) e; rw [norm_one] at this; linarith⟩
  obtain ⟨hl1, hu1⟩ := hB _ he1'
  obtain ⟨hl2, hu2⟩ := hB _ he2'
  intro h0
  have hfac : (1 + ε1 x) * (1 + ε2 x) = (1 + ε1 x) * ε2' x - ε1' x * (1 + ε2 x) := by
    have hE : Complex.exp (-((1 : ℝ) : ℂ) * x) * Complex.exp (-((2 : ℝ) : ℂ) * x) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    apply mul_left_cancel₀ hE
    push_cast at h0 ⊢
    linear_combination -h0
  have := congrArg norm hfac
  rw [norm_mul] at this
  have hr : ‖(1 + ε1 x) * ε2' x - ε1' x * (1 + ε2 x)‖ ≤ 41 / 40 * (1 / 20) * 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [norm_nonneg (ε1' x), norm_nonneg (ε2' x), norm_nonneg (1 + ε1 x),
      norm_nonneg (1 + ε2 x)]
  nlinarith

/-- Cauchy–Schwarz: `∫ |f| |g| ≤ (∫ |f|²)^{1/2} (∫ |g|²)^{1/2}` for `f, g ∈ L²`. -/
theorem integral_norm_mul_norm_le_sqrt {μ : Measure ℝ} {f g : ℝ → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ∫ t, ‖f t‖ * ‖g t‖ ∂μ ≤ √(∫ t, ‖f t‖ ^ 2 ∂μ) * √(∫ t, ‖g t‖ ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

/-- A function continuous on `[x, d]` is in `L²(x, d)`. -/
theorem memLp_two_of_continuousOn_Icc {f : ℝ → ℂ} {x d : ℝ} (hf : ContinuousOn f (Icc x d)) :
    MemLp f 2 (volume.restrict (Ioc x d)) :=
  (memLp_two_iff_integrable_sq_norm ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc)).mpr ((hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

/-- The `L²` estimate behind Weyl's alternative: if `W₀ f = P u - Q v` on `(a, d]` with
`u, v ∈ L²(a, d)`, `|P(t)| ≤ |P(d)| + |κ| ∫_t^d |f| |v|`, the same for `Q` with `u`, and
`∫_a^d (|u|² + |v|²)` is small compared with `|W₀|/|κ|`, then `|f|²` is integrable on
`(a, d]`. -/
theorem integrableOn_sq_of_variation {f u v P Q : ℝ → ℂ} {a d : ℝ} {W0 κ : ℂ} (had : a < d)
    (hW0 : W0 ≠ 0) (hf : ContinuousOn f (Ioc a d))
    (hu : MemLp u 2 (volume.restrict (Ioc a d))) (hv : MemLp v 2 (volume.restrict (Ioc a d)))
    (hrep : ∀ t ∈ Ioc a d, W0 * f t = P t * u t - Q t * v t)
    (hP : ∀ t ∈ Ioc a d, ‖P t‖ ≤ ‖P d‖ + ‖κ‖ * ∫ s in Ioc t d, ‖f s‖ * ‖v s‖)
    (hQ : ∀ t ∈ Ioc a d, ‖Q t‖ ≤ ‖Q d‖ + ‖κ‖ * ∫ s in Ioc t d, ‖f s‖ * ‖u s‖)
    (hsmall : 2 * ‖κ‖ * ∫ s in Ioc a d, (‖u s‖ ^ 2 + ‖v s‖ ^ 2) ≤ ‖W0‖ / 2) :
    IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioc a d) := by
  set U := ∫ s in Ioc a d, (‖u s‖ ^ 2 + ‖v s‖ ^ 2)
  set K := ‖P d‖ + ‖Q d‖
  have hW : 0 < ‖W0‖ := norm_pos_iff.mpr hW0
  have hiu : IntegrableOn (fun s => ‖u s‖ ^ 2) (Ioc a d) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hiv : IntegrableOn (fun s => ‖v s‖ ^ 2) (Ioc a d) :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hg : IntegrableOn (fun s => ‖u s‖ ^ 2 + ‖v s‖ ^ 2) (Ioc a d) := hiu.add hiv
  have hfx (x : ℝ) (hx : a < x) : MemLp f 2 (volume.restrict (Ioc x d)) :=
    memLp_two_of_continuousOn_Icc (hf.mono fun t ht => ⟨hx.trans_le ht.1, ht.2⟩)
  have hsub (x : ℝ) (hx : a < x) : Ioc x d ⊆ Ioc a d := Ioc_subset_Ioc hx.le le_rfl
  have hUx (x : ℝ) (hx : a < x) : ∫ s in Ioc x d, ‖u s‖ ^ 2 ≤ U ∧
      ∫ s in Ioc x d, ‖v s‖ ^ 2 ≤ U ∧ ∫ s in Ioc x d, (‖u s‖ ^ 2 + ‖v s‖ ^ 2) ≤ U := by
    have h3 : ∫ s in Ioc x d, (‖u s‖ ^ 2 + ‖v s‖ ^ 2) ≤ U :=
      setIntegral_mono_set hg (Eventually.of_forall fun s => by positivity)
        (Eventually.of_forall (hsub x hx))
    rw [integral_add (hiu.mono_set (hsub x hx)) (hiv.mono_set (hsub x hx))] at h3
    have h1 : 0 ≤ ∫ s in Ioc x d, ‖u s‖ ^ 2 := setIntegral_nonneg measurableSet_Ioc fun _ _ => by
      positivity
    have h2 : 0 ≤ ∫ s in Ioc x d, ‖v s‖ ^ 2 := setIntegral_nonneg measurableSet_Ioc fun _ _ => by
      positivity
    refine ⟨by linarith, by linarith, ?_⟩
    rw [integral_add (hiu.mono_set (hsub x hx)) (hiv.mono_set (hsub x hx))]
    exact h3
  set M := (2 * √(2 * U) * K / ‖W0‖) ^ 2
  have hif (x : ℝ) (hx : a < x) : IntegrableOn (fun s => ‖f s‖ ^ 2) (Ioc x d) :=
    (memLp_two_iff_integrable_sq_norm (hfx x hx).aestronglyMeasurable).mp (hfx x hx)
  have hU0 : 0 ≤ U := setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity
  have hbound (x : ℝ) (hx : a < x) : ∫ s in Ioc x d, ‖f s‖ ^ 2 ≤ M := by
    set F := ∫ s in Ioc x d, ‖f s‖ ^ 2
    have hF0 : 0 ≤ F := setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity
    set c := ‖κ‖ * (√F * √U)
    have hcs (t : ℝ) (ht : t ∈ Ioc x d) (w : ℝ → ℂ) (hw : MemLp w 2 (volume.restrict (Ioc a d)))
        (hwU : ∫ s in Ioc t d, ‖w s‖ ^ 2 ≤ U) : ‖κ‖ * ∫ s in Ioc t d, ‖f s‖ * ‖w s‖ ≤ c := by
      have hxt : a < t := hx.trans ht.1
      refine mul_le_mul_of_nonneg_left ((integral_norm_mul_norm_le_sqrt (hfx t hxt)
        (hw.mono_measure (Measure.restrict_mono (hsub t hxt) le_rfl))).trans ?_) (norm_nonneg _)
      gcongr
      exact setIntegral_mono_set (hif x hx) (Eventually.of_forall fun s => by positivity)
        (Eventually.of_forall (Ioc_subset_Ioc ht.1.le le_rfl))
    have hpt (t : ℝ) (ht : t ∈ Ioc x d) :
        ‖W0‖ ^ 2 * ‖f t‖ ^ 2 ≤ 2 * (K + c) ^ 2 * (‖u t‖ ^ 2 + ‖v t‖ ^ 2) := by
      have htad : t ∈ Ioc a d := hsub x hx ht
      have hPt : ‖P t‖ ≤ K + c := (hP t htad).trans (by
        linarith [hcs t ht v hv (hUx t htad.1).2.1, norm_nonneg (Q d)])
      have hQt : ‖Q t‖ ≤ K + c := (hQ t htad).trans (by
        linarith [hcs t ht u hu (hUx t htad.1).1, norm_nonneg (P d)])
      have h1 : ‖W0‖ * ‖f t‖ ≤ (K + c) * (‖u t‖ + ‖v t‖) := by
        rw [← norm_mul, hrep t htad]
        calc _ ≤ ‖P t‖ * ‖u t‖ + ‖Q t‖ * ‖v t‖ := by
              rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
          _ ≤ _ := by nlinarith [norm_nonneg (u t), norm_nonneg (v t)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, mul_pow] at h2
      nlinarith [sq_nonneg (‖u t‖ - ‖v t‖), sq_nonneg (K + c)]
    have hint : ‖W0‖ ^ 2 * F ≤ 2 * (K + c) ^ 2 * U := by
      rw [← integral_const_mul]
      calc ∫ s in Ioc x d, ‖W0‖ ^ 2 * ‖f s‖ ^ 2
          ≤ ∫ s in Ioc x d, 2 * (K + c) ^ 2 * (‖u s‖ ^ 2 + ‖v s‖ ^ 2) :=
            setIntegral_mono_on ((hif x hx).const_mul _) ((hg.mono_set (hsub x hx)).const_mul _)
              measurableSet_Ioc hpt
        _ = 2 * (K + c) ^ 2 * ∫ s in Ioc x d, (‖u s‖ ^ 2 + ‖v s‖ ^ 2) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hUx x hx).2.2 (by positivity)
    have hs : ‖W0‖ * √F ≤ √(2 * U) * (K + c) := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hF0, Real.sq_sqrt (by positivity)]
      linarith
    have hc' : √(2 * U) * c ≤ ‖W0‖ / 2 * √F := by
      have h1 : √(2 * U) * √U = √2 * U := by
        rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt hU0]
      have h2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      calc √(2 * U) * c = √2 * U * ‖κ‖ * √F := by simp only [c]; rw [← h1]; ring
        _ ≤ 2 * ‖κ‖ * U * √F := by
          have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ U * ‖κ‖ * √F)
          linarith
        _ ≤ _ := by gcongr
    have hsF : √F ≤ 2 * √(2 * U) * K / ‖W0‖ := by
      rw [le_div_iff₀ hW]
      nlinarith
    calc F = √F ^ 2 := (Real.sq_sqrt hF0).symm
      _ ≤ M := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsF 2
  set ai : ℕ → ℝ := fun i => a + (d - a) / 2 * (1 / ((i : ℝ) + 1))
  have hai (i : ℕ) : a < ai i := by
    have : 0 < (d - a) / 2 * (1 / ((i : ℝ) + 1)) := by
      have := sub_pos.mpr had; positivity
    simp only [ai]; linarith
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := M) (l := atTop) (a := ai)
    (fun i => hif _ (hai i)) ?_
    (Eventually.of_forall fun i => ?_)
  · have := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((d - a) / 2)).const_add a
    rw [mul_zero, add_zero] at this
    exact this
  · simp only [norm_pow, norm_norm]
    exact hbound _ (hai i)

end WeylHelpers

end DLMF.AlgebraicAnalytic
