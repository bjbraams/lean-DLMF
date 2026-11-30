/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sturm–Liouville systems and the Liouville normal form (DLMF §1.13(viii))

The Sturm–Liouville equation 1.13.26 `(p u')' + (λρ - q) u = 0` on `[a, b]` with unmixed
(1.13.27) or periodic (1.13.28) boundary conditions, and its Liouville normal form.

## Main results

* `regularSturmLiouville_eigenvalues`: the eigenvalues of a regular system form a sequence
  tending to `+∞`.
* `liouville_normal_form`: the Liouville transformation 1.13.30 `t = ∫_a^x √(ρ/p)`,
  `w(t) = u(x) (pρ)^{1/4}` to the normal form 1.13.29 `ẅ + (λ - q̂(t)) w = 0` with `q̂` as in
  1.13.31.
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

-- The continuity of q is part of the stated regularity assumptions. The flux identity
-- uses the equation pointwise.
-- `_hq` is a hypothesis of the source statement (DLMF 1.13.E29); the proof does not use it.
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
    (hq : ContinuousOn q (Icc a b)) (hpos : ∀ x, 0 < p x ∧ 0 < ρ x)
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
  sorry

/-- DLMF §1.13(viii), eigenvalues and periodic boundary conditions: as in
`liouville_eigenvalues_unmixed`, the periodic system 1.13.26, 1.13.28 and the periodic normal
form on `[0, c]` have the same eigenvalues, provided `m = (pρ)^{1/4}`, `m'` and `ρ/p` take the
same values at `a` and `b` (needed for periodicity to be preserved; see the module docstring). -/
@[dlmf 1.13.viii]
theorem liouville_eigenvalues_periodic {p q ρ T X qhat : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : ContDiff ℝ 2 p) (hρ : ContDiff ℝ 2 ρ)
    (hq : ContinuousOn q (Icc a b)) (hpos : ∀ x, 0 < p x ∧ 0 < ρ x)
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
  sorry

end DLMF.AlgebraicAnalytic
