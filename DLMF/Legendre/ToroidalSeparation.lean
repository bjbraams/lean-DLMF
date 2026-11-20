/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Toroidal
public import DLMFMathlib.Analysis.Calculus.OrthogonalCoordinates
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Toroidal separation of Laplace's equation

The chart is a Euclidean-space bridge to the canonical DLMF toroidal coordinates.
Its orthogonality follows from the derivatives of its cylindrical radius and height.
The pulled-back Laplacian uses the smooth chart and its diagonal metric. The radial equations
use the chain rule under the hyperbolic cosine and the associated Legendre equation.
Kristensson, *Second Order Differential Equations*,
Chapter 6, Example 6.2, pp. 120–121; DLMF §14.19.
-/

public noncomputable section

open Complex EuclideanSpace Filter Laplacian Set
open scoped Real Topology

namespace DLMF.Legendre

/-- The canonical triple-valued toroidal map viewed as a Euclidean chart.
No normalization is changed: the entries are those of `toroidalCoordinates`.
Kristensson, Chapter 6, Example 6.2, pp. 120–121. -/
@[expose]
def toroidalCoordinateChart (c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let p := toroidalCoordinates c (q 0) (q 1) (q 2)
  WithLp.toLp 2 ![p.1, p.2.1, p.2.2]

/-- The Euclidean chart uses exactly the existing canonical toroidal coordinates. -/
theorem toroidalCoordinateChart_def (c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    toroidalCoordinateChart c q =
      let p := toroidalCoordinates c (q 0) (q 1) (q 2)
      WithLp.toLp 2 ![p.1, p.2.1, p.2.2] := rfl

/-- The common toroidal denominator is positive on the positive radial chart. -/
private theorem toroidalCoordinateDenominator_pos (q : EuclideanSpace ℝ (Fin 3)) (hq : 0 < q 0) :
    0 < Real.cosh (q 0) - Real.cos (q 1) :=
  sub_pos.mpr ((Real.cos_le_one (q 1)).trans_lt (Real.one_lt_cosh.mpr hq.ne'))

/-- The toroidal coordinate chart is twice continuously differentiable wherever
the radial coordinate is positive. -/
private theorem contDiffAt_toroidalCoordinateChart (c : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (hq : 0 < q 0) : ContDiffAt ℝ 2 (toroidalCoordinateChart c) q := by
  have hproj (j : Fin 3) : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) => p j) q :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) j).contDiff.contDiffAt
  have hd := (hproj 0).cosh.sub (hproj 1).cos
  have hne := (toroidalCoordinateDenominator_pos q hq).ne'
  have hconst : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 3) => c) q := contDiffAt_const
  have hS := hconst.mul (hproj 0).sinh
  have hs := hconst.mul (hproj 1).sin
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact (hS.mul (hproj 2).cos).div hd hne
  · exact (hS.mul (hproj 2).sin).div hd hne
  · exact hs.div hd hne

set_option linter.unusedVariables.analyzeTactics true in
/-- The toroidal metric is diagonal with scales `c/D,c/D,c*sinh(eta)/D`,
where `D=cosh(eta)-cos(theta)`. Kristensson, Example 6.2, pp. 120–121. -/
theorem inner_fderiv_toroidalCoordinateChart {c : ℝ} (hc : 0 < c)
    (q : EuclideanSpace ℝ (Fin 3)) (heta : 0 < q 0) (i j : Fin 3) :
    inner ℝ (fderiv ℝ (toroidalCoordinateChart c) q (EuclideanSpace.single i 1))
      (fderiv ℝ (toroidalCoordinateChart c) q (EuclideanSpace.single j 1)) =
      if i = j then
        (if i = 2 then c * Real.sinh (q 0) else c) ^ 2 /
          (Real.cosh (q 0) - Real.cos (q 1)) ^ 2
      else 0 := by
  -- The Gram identity holds for every real scale parameter.
  clear hc
  let S := Real.sinh (q 0)
  let C := Real.cosh (q 0)
  let s := Real.sin (q 1)
  let k := Real.cos (q 1)
  let B := Real.cos (q 2)
  let b := Real.sin (q 2)
  let D := C - k
  have hD : 0 < D := toroidalCoordinateDenominator_pos q heta
  let R := c * S / D
  let U := c * (1 - C * k) / D ^ 2
  let V := -(c * S * s) / D ^ 2
  have hchart : DifferentiableAt ℝ (toroidalCoordinateChart c) q :=
    (contDiffAt_toroidalCoordinateChart c q heta).differentiableAt (by norm_num)
  have hcomponent (i l : Fin 3) :
      (fderiv ℝ (toroidalCoordinateChart c) q (EuclideanSpace.single i 1)) l =
        deriv (fun t : ℝ => toroidalCoordinateChart c
          (q + t • EuclideanSpace.single i 1) l) 0 := by
    let P := PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) l
    have hP := P.hasFDerivAt.comp q hchart.hasFDerivAt
    have he := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      f (EuclideanSpace.single i 1)) hP.fderiv
    change fderiv ℝ (fun p => toroidalCoordinateChart c p l) q
      (EuclideanSpace.single i 1) =
        (fderiv ℝ (toroidalCoordinateChart c) q (EuclideanSpace.single i 1)) l at he
    have hl : DifferentiableAt ℝ (fun p => toroidalCoordinateChart c p l) q :=
      hP.differentiableAt
    rw [← he, ← hl.lineDeriv_eq_fderiv]
    rfl
  have hcolumn (i : Fin 3) :
      fderiv ℝ (toroidalCoordinateChart c) q (EuclideanSpace.single i 1) =
        WithLp.toLp 2
          ![if i = 0 then U * B else if i = 1 then V * B else -R * b,
            if i = 0 then U * b else if i = 1 then V * b else R * B,
            if i = 0 then V else if i = 1 then -U else 0] := by
    let p := fun t : ℝ => q + t • EuclideanSpace.single i 1
    let dij (l : Fin 3) : ℝ := if i = l then 1 else 0
    have hp₀ : p 0 = q := by simp [p]
    have hcoord (l : Fin 3) : HasDerivAt (fun t => p t l) (dij l) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (dij l)).const_add (q l)
      simp only [id_eq, one_mul] at h
      convert h using 1
      funext t
      simp [p, dij, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
        PiLp.single_apply, smul_eq_mul, eq_comm]
    have hS : HasDerivAt (fun t => Real.sinh (p t 0)) (C * dij 0) 0 := by
      simpa only [C, Function.comp_def, hp₀] using
        (Real.hasDerivAt_sinh (p 0 0)).comp (h := fun t : ℝ => p t 0) 0 (hcoord 0)
    have hC : HasDerivAt (fun t => Real.cosh (p t 0)) (S * dij 0) 0 := by
      simpa only [S, Function.comp_def, hp₀] using
        (Real.hasDerivAt_cosh (p 0 0)).comp (h := fun t : ℝ => p t 0) 0 (hcoord 0)
    have hs : HasDerivAt (fun t => Real.sin (p t 1)) (k * dij 1) 0 := by
      simpa only [k, Function.comp_def, hp₀] using
        (Real.hasDerivAt_sin (p 0 1)).comp (h := fun t : ℝ => p t 1) 0 (hcoord 1)
    have hk : HasDerivAt (fun t => Real.cos (p t 1)) (-s * dij 1) 0 := by
      simpa only [s, Function.comp_def, hp₀] using
        (Real.hasDerivAt_cos (p 0 1)).comp (h := fun t : ℝ => p t 1) 0 (hcoord 1)
    have hb : HasDerivAt (fun t => Real.sin (p t 2)) (B * dij 2) 0 := by
      simpa only [B, Function.comp_def, hp₀] using
        (Real.hasDerivAt_sin (p 0 2)).comp (h := fun t : ℝ => p t 2) 0 (hcoord 2)
    have hB : HasDerivAt (fun t => Real.cos (p t 2)) (-b * dij 2) 0 := by
      simpa only [b, Function.comp_def, hp₀] using
        (Real.hasDerivAt_cos (p 0 2)).comp (h := fun t : ℝ => p t 2) 0 (hcoord 2)
    have hden : HasDerivAt (fun t => Real.cosh (p t 0) - Real.cos (p t 1))
        (S * dij 0 - (-s * dij 1)) 0 := hC.sub hk
    have hn : Real.cosh (p 0 0) - Real.cos (p 0 1) ≠ 0 := by
      simpa only [hp₀] using hD.ne'
    have htr : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (q 0)
    have htr' : s ^ 2 + k ^ 2 = 1 := Real.sin_sq_add_cos_sq (q 1)
    have hrad : HasDerivAt (fun t => c * Real.sinh (p t 0) /
        (Real.cosh (p t 0) - Real.cos (p t 1))) (U * dij 0 + V * dij 1) 0 := by
      convert (hS.const_mul c).div hden hn using 1
      simp only [hp₀, U, V, D]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      congr 1
      change c * (1 - C * k) * dij 0 + -(c * S * s) * dij 1 =
        c * (C * dij 0) * (C - k) - c * S * (S * dij 0 - -s * dij 1)
      linear_combination -(c * dij 0) * htr
    have hver : HasDerivAt (fun t => c * Real.sin (p t 1) /
        (Real.cosh (p t 0) - Real.cos (p t 1))) (V * dij 0 - U * dij 1) 0 := by
      convert (hs.const_mul c).div hden hn using 1
      simp only [hp₀, U, V, D]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
      congr 1
      change -(c * S * s) * dij 0 - c * (1 - C * k) * dij 1 =
        c * (k * dij 1) * (C - k) - c * s * (S * dij 0 - -s * dij 1)
      linear_combination c * dij 1 * htr'
    ext l
    rw [hcomponent]
    fin_cases l
    · change deriv (fun t : ℝ => c * Real.sinh (p t 0) * Real.cos (p t 2) /
          (Real.cosh (p t 0) - Real.cos (p t 1))) 0 = _
      rw [show (fun t : ℝ => c * Real.sinh (p t 0) * Real.cos (p t 2) /
          (Real.cosh (p t 0) - Real.cos (p t 1))) =
          (fun t : ℝ => (c * Real.sinh (p t 0) /
            (Real.cosh (p t 0) - Real.cos (p t 1))) * Real.cos (p t 2)) by
          funext t; ring]
      have he := (hrad.mul hB).deriv
      simp only [Pi.mul_def] at he
      rw [he]
      fin_cases i <;> simp [dij, R, hp₀, D, S, C, k, B, b]
    · change deriv (fun t : ℝ => c * Real.sinh (p t 0) * Real.sin (p t 2) /
          (Real.cosh (p t 0) - Real.cos (p t 1))) 0 = _
      rw [show (fun t : ℝ => c * Real.sinh (p t 0) * Real.sin (p t 2) /
          (Real.cosh (p t 0) - Real.cos (p t 1))) =
          (fun t : ℝ => (c * Real.sinh (p t 0) /
            (Real.cosh (p t 0) - Real.cos (p t 1))) * Real.sin (p t 2)) by
          funext t; ring]
      have he := (hrad.mul hb).deriv
      simp only [Pi.mul_def] at he
      rw [he]
      fin_cases i <;> simp [dij, R, hp₀, D, S, C, k, B, b]
    · change deriv (fun t : ℝ => c * Real.sin (p t 1) /
          (Real.cosh (p t 0) - Real.cos (p t 1))) 0 = _
      rw [hver.deriv]
      fin_cases i <;> simp [dij]
  have hnorm : U ^ 2 + V ^ 2 = c ^ 2 / D ^ 2 := by
    have hS₂ : S ^ 2 = C ^ 2 - 1 := by
      linarith only [Real.cosh_sq_sub_sinh_sq (q 0)]
    have hs₂ : s ^ 2 = 1 - k ^ 2 := by
      linarith only [Real.sin_sq_add_cos_sq (q 1)]
    have hD₂ : (1 - C * k) ^ 2 + S ^ 2 * s ^ 2 = D ^ 2 := by
      rw [hS₂, hs₂]
      dsimp only [D]
      ring
    dsimp only [U, V]
    field_simp
    linear_combination c ^ 2 * hD₂
  have htrig : B ^ 2 + b ^ 2 = 1 := Real.cos_sq_add_sin_sq (q 2)
  have hR₂ : R ^ 2 = (c * S) ^ 2 / D ^ 2 := div_pow _ _ _
  change _ = if i = j then (if i = 2 then c * S else c) ^ 2 / D ^ 2 else 0
  rw [hcolumn i, hcolumn j, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]
  fin_cases i <;> fin_cases j <;> simp
  all_goals first
    | (ring; done)
    | linear_combination U ^ 2 * htrig + hnorm
    | linear_combination V ^ 2 * htrig + hnorm
    | linear_combination U * V * htrig
    | linear_combination R ^ 2 * htrig + hR₂

/-- The Cartesian Laplacian equals the orthogonal metric-divergence expression
in toroidal coordinates. Kristensson, Example 6.2, pp. 120–121. -/
theorem laplacian_toroidalCoordinateChart {c : ℝ} (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (q : EuclideanSpace ℝ (Fin 3))
    (heta : 0 < q 0) (hu : ContDiffAt ℝ 2 u (toroidalCoordinateChart c q)) :
    laplacian u (toroidalCoordinateChart c q) =
      orthogonalLaplacian (fun j p =>
        (if j = 2 then c * Real.sinh (p 0) else c) /
          (Real.cosh (p 0) - Real.cos (p 1))) (u ∘ toroidalCoordinateChart c) q := by
  have hproj (j : Fin 3) : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) => p j) q :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) j).contDiff.contDiffAt
  have hD := (hproj 0).cosh.sub (hproj 1).cos
  have hDne := (toroidalCoordinateDenominator_pos q heta).ne'
  apply laplacian_comp_eq_orthogonalLaplacian_of_contDiffAt
    (contDiffAt_toroidalCoordinateChart c q heta) hu
  · intro j
    have hnum : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) =>
        if j = 2 then c * Real.sinh (p 0) else c) q := by
      by_cases h : j = 2
      · have hconst : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 3) => c) q :=
          contDiffAt_const
        simpa only [h, ↓reduceIte] using hconst.mul (hproj 0).sinh
      · simpa only [h, ↓reduceIte] using (contDiffAt_const (c := c))
    exact (hnum.div hD hDne).differentiableAt (by norm_num)
  · intro j
    refine div_ne_zero ?_ hDne
    by_cases h : j = 2
    · simp only [h, ↓reduceIte]
      exact mul_ne_zero hc.ne' (Real.sinh_pos_iff.mpr heta).ne'
    · simpa only [h, ↓reduceIte] using hc.ne'
  · filter_upwards [(hproj 0).continuousAt.tendsto.eventually_const_lt heta] with p hp
    intro i j
    simpa only [div_pow] using inner_fderiv_toroidalCoordinateChart hc p hp i j

/-- The separated toroidal product is harmonic in the toroidal metric.
The square-root prefactor is essential to obtain degree `n-1/2`.
Kristensson, Example 6.2, pp. 120–121. -/
theorem laplace_toroidal_product (X Y Z : ℝ → ℂ) (m n : ℤ)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin 3)) (heta : 0 < q 0)
    (hX : ContDiffAt ℝ 2 X (q 1)) (hY : ContDiffAt ℝ 2 Y (q 0))
    (hZ : ContDiffAt ℝ 2 Z (q 2))
    (hXode : iteratedDeriv 2 X (q 1) + (n : ℂ) ^ 2 * X (q 1) = 0)
    (hZode : iteratedDeriv 2 Z (q 2) + (m : ℂ) ^ 2 * Z (q 2) = 0)
    (hYode : iteratedDeriv 2 Y (q 0) +
      (Real.cosh (q 0) / Real.sinh (q 0) : ℝ) * deriv Y (q 0) -
      ((n : ℂ) ^ 2 - 1 / 4 + (m : ℂ) ^ 2 / (Real.sinh (q 0) : ℂ) ^ 2) * Y (q 0) = 0) :
    let U := fun p : EuclideanSpace ℝ (Fin 3) =>
      (Real.sqrt (Real.cosh (p 0) - Real.cos (p 1)) : ℂ) * X (p 1) * Y (p 0) * Z (p 2)
    orthogonalLaplacian (fun j p =>
      (if j = 2 then c * Real.sinh (p 0) else c) /
        (Real.cosh (p 0) - Real.cos (p 1))) U q = 0 := by
  sorry

/-- Pulling the associated Legendre equation back along the hyperbolic cosine. -/
private theorem cosh_satisfies_associated_equation {f : ℂ → ℂ} (ν μ : ℂ)
    {u : ℝ} (hu : 0 < u)
    (hf : AnalyticAt ℂ f (Real.cosh u : ℂ))
    (hode : (1 - (Real.cosh u : ℂ) ^ 2) * iteratedDeriv 2 f (Real.cosh u) -
      2 * Real.cosh u * deriv f (Real.cosh u) +
      (ν * (ν + 1) - μ ^ 2 / (1 - (Real.cosh u : ℂ) ^ 2)) * f (Real.cosh u) = 0) :
    let Y := fun t : ℝ => f (Real.cosh t)
    iteratedDeriv 2 Y u + (Real.cosh u / Real.sinh u : ℝ) * deriv Y u -
      (ν * (ν + 1) + μ ^ 2 / (Real.sinh u : ℂ) ^ 2) * Y u = 0 := by
  dsimp only
  have h₁ : deriv (fun t : ℝ => f (Real.cosh t)) u =
      deriv f (Real.cosh u) * (Real.sinh u : ℂ) :=
    (hf.differentiableAt.hasDerivAt.comp u (Real.hasDerivAt_cosh u).ofReal_comp).deriv
  have ha : deriv (fun t : ℝ => f (Real.cosh t)) =ᶠ[𝓝 u]
      fun t => deriv f (Real.cosh t) * (Real.sinh t : ℂ) := by
    filter_upwards [(continuous_ofReal.comp Real.continuous_cosh).continuousAt.preimage_mem_nhds
      hf.eventually_analyticAt] with t ht
    exact (ht.differentiableAt.hasDerivAt.comp t (Real.hasDerivAt_cosh t).ofReal_comp).deriv
  have h₂ :=
    ((hf.deriv.differentiableAt.hasDerivAt.comp u (Real.hasDerivAt_cosh u).ofReal_comp).mul
      (Real.hasDerivAt_sinh u).ofReal_comp).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hode ⊢
  simp only [Pi.mul_def, Function.comp_def] at h₂
  rw [ha.deriv_eq, h₂, h₁, ofReal_div]
  have hs : (Real.sinh u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hu).ne'
  have hch : 1 - (Real.cosh u : ℂ) ^ 2 = -(Real.sinh u : ℂ) ^ 2 := by
    exact_mod_cast (by linarith only [Real.cosh_sq_sub_sinh_sq u] :
      1 - Real.cosh u ^ 2 = -Real.sinh u ^ 2)
  rw [hch, div_neg] at hode
  linear_combination (norm := (field_simp [hs]; ring)) -hode

/-- The associated Legendre radial function at `cosh(eta)` solves the toroidal
radial equation of degree `nu`. Kristensson, Example 6.2, pp. 120–121. -/
theorem associatedP_cosh_differential_equation (ν μ : ℂ) {eta : ℝ} (heta : 0 < eta) :
    let Y := fun t : ℝ => associatedP ν μ (Real.cosh t)
    iteratedDeriv 2 Y eta + (Real.cosh eta / Real.sinh eta : ℝ) * deriv Y eta -
      (ν * (ν + 1) + μ ^ 2 / (Real.sinh eta : ℂ) ^ 2) * Y eta = 0 := by
  have h : (Real.cosh eta : ℂ) - 1 ∈ slitPlane := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane]
    exact sub_pos.mpr (Real.one_lt_cosh.mpr heta.ne')
  exact cosh_satisfies_associated_equation ν μ heta (associatedP_analytic ν μ _ h)
    (associatedP_ode ν μ h)

/-- The regularized associated Legendre function of the second kind supplies the
second toroidal radial solution. Kristensson, Example 6.2, pp. 120–121. -/
theorem olverQ_cosh_differential_equation (ν μ : ℂ) {eta : ℝ} (heta : 0 < eta) :
    let Y := fun t : ℝ => olverQ ν μ (Real.cosh t)
    iteratedDeriv 2 Y eta + (Real.cosh eta / Real.sinh eta : ℝ) * deriv Y eta -
      (ν * (ν + 1) + μ ^ 2 / (Real.sinh eta : ℂ) ^ 2) * Y eta = 0 := by
  have h : (Real.cosh eta : ℂ) - 1 ∈ slitPlane := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane]
    exact sub_pos.mpr (Real.one_lt_cosh.mpr heta.ne')
  exact cosh_satisfies_associated_equation ν μ heta (olverQ_analytic ν μ _ h)
    (olverQ_ode ν μ h)

end DLMF.Legendre
