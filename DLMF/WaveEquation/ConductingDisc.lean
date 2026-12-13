/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import DLMFMathlib.Analysis.Calculus.OrthogonalCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The potential of a conducting unit disc

Temme, *Special Functions* (1996), Exercise 10.3, pp. 273–274. With the oblate radial
coordinate `ξ(p)` of the unit disc in the plane `z = 0`, the potential
`V(p) = 1 - (2/π) arctan ξ(p)` is harmonic off the closed disc, equal to `1` on it and vanishes
at infinity. The potential is continuous at the rim; its normal flux is stated only on the open
disc.

## Main definitions

* `conductingDiscCoordinate`: the oblate radial coordinate `ξ(p)`.
* `conductingDiscPotential`: the potential `V(p)`.

## Main results

* `continuous_conductingDiscPotential`, `laplacian_conductingDiscPotential`: continuity
  everywhere and harmonicity off the closed disc.
* `conductingDiscPotential_eq_one`, `tendsto_conductingDiscPotential`: the boundary value on the
  disc and the limit at infinity.
* `conductingDiscPotential_plane`: `V(r, 0, 0) = (2/π) arcsin(1/r)` for `r > 1`.
* `hasDerivWithinAt_conductingDiscPotential_normal`: the one-sided normal derivative
  `-2/(π √(1 - x² - y²))` on the open disc.

-/

public noncomputable section
open Filter Set Laplacian EuclideanSpace
open scoped Topology
namespace DLMF.WaveEquation.Real

/-- The oblate radial coordinate associated with the unit conducting disc,
Temme Exercise 10.3. -/
@[expose]
def conductingDiscCoordinate (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let s := 1 + (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2
  Real.sqrt ((s + Real.sqrt (s ^ 2 - 4 * ((p 0) ^ 2 + (p 1) ^ 2))) / 2 - 1)

/-- The unit-voltage potential outside the unit disc in `z=0`, continued continuously
onto the disc. Temme Exercise 10.3. -/
@[expose]
def conductingDiscPotential (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - 2 / _root_.Real.pi * _root_.Real.arctan (conductingDiscCoordinate p)

/-- The defining oblate coordinate, Temme Exercise 10.3. -/
theorem conductingDiscCoordinate_def (p : EuclideanSpace ℝ (Fin 3)) :
    conductingDiscCoordinate p =
      let s := 1 + (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2
      Real.sqrt ((s + Real.sqrt (s ^ 2 - 4 * ((p 0) ^ 2 + (p 1) ^ 2))) / 2 - 1) := rfl

/-- The potential in oblate radius, Temme Exercise 10.3. -/
theorem conductingDiscPotential_def (p : EuclideanSpace ℝ (Fin 3)) :
    conductingDiscPotential p =
      1 - 2 / _root_.Real.pi * _root_.Real.arctan (conductingDiscCoordinate p) := rfl

/-- The conducting-disc potential is globally continuous, including the rim,
Temme Exercise 10.3. -/
theorem continuous_conductingDiscPotential : Continuous conductingDiscPotential := by
  unfold conductingDiscPotential conductingDiscCoordinate
  fun_prop

/-- The Laplacian in three dimensions is the sum of the second derivatives along the coordinate
lines. -/
private theorem laplacian_eq_sum_second_coordinateLine
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hf : ContDiffAt ℝ 2 f p) : laplacian f p =
      ∑ i : Fin 3, deriv (deriv (f ∘ coordinateLine p i)) (p i) := by
  let h := fun _ : Fin 3 => fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ)
  have hh (i : Fin 3) : DifferentiableAt ℝ (h i) p := differentiableAt_const _
  have hn (i : Fin 3) : h i p ≠ 0 := one_ne_zero
  have hm : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 p, ∀ i j : Fin 3,
      inner ℝ (fderiv ℝ id q (EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ id q (EuclideanSpace.single j (1 : ℝ))) =
      if i = j then (h i q) ^ 2 else 0 := by
    exact Eventually.of_forall fun q i j => by
      rw [fderiv_id]
      simp only [ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_left, conj_trivial,
        one_mul, h, one_pow, PiLp.single_apply]
  have he := laplacian_comp_eq_orthogonalLaplacian_of_contDiffAt (φ := id)
    (u := f) (ξ := p) contDiffAt_id hf hh hn hm
  rw [id_eq, Function.comp_id] at he
  rw [he, orthogonalLaplacian_eq_sum_deriv_coordinateLine h f p hh hn hf]
  simp [h]

/-- The exterior of the closed conducting disc: points off the plane `z = 0` or outside the
unit circle in it. -/
private def discExterior : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 ≠ 0 ∨ 1 < (p 0) ^ 2 + (p 1) ^ 2}

/-- The exterior of the closed conducting disc is open. -/
private theorem isOpen_discExterior : IsOpen discExterior := by
  have hz : Continuous (fun p : EuclideanSpace ℝ (Fin 3) => p 2) := by fun_prop
  have hr : Continuous (fun p : EuclideanSpace ℝ (Fin 3) => (p 0) ^ 2 + (p 1) ^ 2) := by
    fun_prop
  exact (isOpen_ne_fun hz continuous_const).union (isOpen_lt continuous_const hr)

/-- The squared distance `x² + y² + z²` from the origin. -/
private def radiusSq (q : EuclideanSpace ℝ (Fin 3)) : ℝ := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2

/-- The discriminant `(r² - 1)² + 4z²` of the quadratic satisfied by the squared oblate
radius. -/
private def discDiscriminant (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (radiusSq q - 1) ^ 2 + 4 * (q 2) ^ 2

/-- The squared oblate radius `ξ² = (r² - 1 + √Δ) / 2`. -/
private def oblateRadiusSq (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (radiusSq q - 1 + _root_.Real.sqrt (discDiscriminant q)) / 2

/-- The indicator `δ_{i2}` of the axis direction `z`. -/
private def axisIndicator (i : Fin 3) : ℝ := if i = 2 then 1 else 0

/-- Off the closed disc the discriminant `Δ` is positive. -/
private theorem discDiscriminant_pos {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ discExterior) :
    0 < discDiscriminant q := by
  unfold discDiscriminant
  rcases hq with hz | hrq
  · positivity
  · have h : 0 < radiusSq q - 1 := by unfold radiusSq; linarith [sq_nonneg (q 2)]
    positivity

/-- The identity `2ξ² + 1 - r² = √Δ`. -/
private theorem two_mul_oblateRadiusSq_add_one_sub (q : EuclideanSpace ℝ (Fin 3)) :
    2 * oblateRadiusSq q + 1 - radiusSq q = _root_.Real.sqrt (discDiscriminant q) := by
  unfold oblateRadiusSq
  ring

/-- The squared oblate radius is a root of `u² + (1 - r²) u - z² = 0`. -/
private theorem oblateRadiusSq_quadratic (q : EuclideanSpace ℝ (Fin 3)) :
    oblateRadiusSq q ^ 2 + (1 - radiusSq q) * oblateRadiusSq q - (q 2) ^ 2 = 0 := by
  have hsq := _root_.Real.sq_sqrt
    (show 0 ≤ discDiscriminant q from by unfold discDiscriminant; positivity)
  unfold oblateRadiusSq
  generalize _root_.Real.sqrt (discDiscriminant q) = s at hsq ⊢
  unfold discDiscriminant at hsq
  linear_combination hsq / 4

/-- Off the closed disc the squared oblate radius is positive. -/
private theorem oblateRadiusSq_pos {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ discExterior) :
    0 < oblateRadiusSq q := by
  have hD := discDiscriminant_pos hq
  have hs := _root_.Real.sq_sqrt hD.le
  have hroot := _root_.Real.sqrt_pos.mpr hD
  unfold oblateRadiusSq
  generalize _root_.Real.sqrt (discDiscriminant q) = s at hs hroot ⊢
  unfold discDiscriminant at hs
  by_cases hrq : 1 ≤ radiusSq q
  · linarith
  · have hqz : q 2 ≠ 0 := by
      rcases hq with h | h
      · exact h
      · exfalso
        apply hrq
        unfold radiusSq
        linarith [sq_nonneg (q 2)]
    have hlt : 1 - radiusSq q < s := by
      by_contra! hle
      have hsq := pow_le_pow_left₀ hroot.le hle 2
      nlinarith [sq_pos_of_ne_zero hqz]
    linarith

/-- The squared radius is smooth. -/
private theorem contDiff_radiusSq : ContDiff ℝ 2 radiusSq := by
  have hcoord (i : Fin 3) : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3) => q i) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) i).contDiff
  unfold radiusSq
  fun_prop

/-- Off the closed disc the squared oblate radius is `C²`. -/
private theorem contDiffAt_oblateRadiusSq {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ discExterior) : ContDiffAt ℝ 2 oblateRadiusSq q := by
  have hcoord (i : Fin 3) : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3) => q i) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) i).contDiff
  have hr := contDiff_radiusSq
  have hD : ContDiff ℝ 2 discDiscriminant := by unfold discDiscriminant; fun_prop
  have hsq := (_root_.Real.contDiffAt_sqrt (discDiscriminant_pos hq).ne').comp q hD.contDiffAt
  exact ((hr.contDiffAt.sub contDiffAt_const).add hsq).div_const 2

/-- The potential as a function of the squared oblate radius,
`Φ(v) = 1 - (2/π) arctan √v`. -/
private def discProfile (v : ℝ) : ℝ :=
  1 - 2 / _root_.Real.pi * _root_.Real.arctan (_root_.Real.sqrt v)

/-- The derivative `Φ'(v) = -1 / (π √v (1 + v))` of the profile. -/
private def discProfileDeriv (v : ℝ) : ℝ :=
  -(1 / _root_.Real.pi) / (_root_.Real.sqrt v * (1 + v))

/-- The profile `Φ` has derivative `Φ'` for `v > 0`. -/
private theorem hasDerivAt_discProfile {v : ℝ} (hv : 0 < v) :
    HasDerivAt discProfile (discProfileDeriv v) v := by
  have hx := (_root_.Real.hasDerivAt_arctan (_root_.Real.sqrt v)).comp v
    (_root_.Real.hasDerivAt_sqrt hv.ne')
  refine ((hx.const_mul _).const_sub 1).congr_deriv ?_
  rw [discProfileDeriv, _root_.Real.sq_sqrt hv.le]
  field_simp [Real.pi_ne_zero, (_root_.Real.sqrt_pos.mpr hv).ne', show 1 + v ≠ 0 by positivity]

/-- The second derivative of the profile: `Φ''(v) = (3v + 1) / (2π √v v (1 + v)²)`. -/
private theorem hasDerivAt_discProfileDeriv {v : ℝ} (hv : 0 < v) : HasDerivAt discProfileDeriv
    ((3 * v + 1) / (2 * _root_.Real.pi * _root_.Real.sqrt v * v * (1 + v) ^ 2)) v := by
  have he := (_root_.Real.hasDerivAt_sqrt hv.ne').fun_mul ((hasDerivAt_id' v).const_add 1)
  have hne : _root_.Real.sqrt v * (1 + v) ≠ 0 := by positivity
  have h := (hasDerivAt_const v (-(1 / _root_.Real.pi))).fun_div he hne
  refine h.congr_deriv ?_
  have hs := _root_.Real.sq_sqrt hv.le
  have hs₀ := (_root_.Real.sqrt_pos.mpr hv).ne'
  generalize _root_.Real.sqrt v = s at hs hs₀ ⊢
  field_simp [Real.pi_ne_zero, hs₀, hv.ne', show 1 + v ≠ 0 by positivity]
  rw [← hs]
  ring

/-- The potential is the profile `Φ` of the squared oblate radius. -/
private theorem conductingDiscPotential_eq_comp :
    conductingDiscPotential = discProfile ∘ oblateRadiusSq := by
  funext q
  have harg : ((1 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) ^ 2 - 4 * (q 0 ^ 2 + q 1 ^ 2)) =
      discDiscriminant q := by simp only [discDiscriminant, radiusSq]; ring
  have hbase : ((1 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) +
      _root_.Real.sqrt (discDiscriminant q)) / 2 - 1 = oblateRadiusSq q := by
    simp only [oblateRadiusSq, radiusSq]; ring
  simp only [conductingDiscPotential_def, conductingDiscCoordinate_def, discProfile,
    Function.comp_apply, harg, hbase]

/-- Off the closed disc the potential is `C²`. -/
private theorem contDiffAt_conductingDiscPotential {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ discExterior) : ContDiffAt ℝ 2 conductingDiscPotential p := by
  rw [conductingDiscPotential_eq_comp]
  have hA : ContDiffAt ℝ 2 (fun v => _root_.Real.arctan (_root_.Real.sqrt v))
      (oblateRadiusSq p) := _root_.Real.contDiff_arctan.contDiffAt.comp _
    (_root_.Real.contDiffAt_sqrt (oblateRadiusSq_pos hp).ne')
  have hΦc : ContDiffAt ℝ 2 discProfile (oblateRadiusSq p) :=
    contDiffAt_const.sub ((contDiffAt_const (c := 2 / _root_.Real.pi)).mul hA)
  exact hΦc.comp p (contDiffAt_oblateRadiusSq hp)

/-! ### Derivatives along the coordinate lines -/

/-- A coordinate line is smooth in its parameter. -/
private theorem contDiff_coordinateLine (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ContDiff ℝ 2 (coordinateLine p i) := by
  unfold coordinateLine
  fun_prop

/-- Near the base point, a coordinate line through a point off the closed disc stays off it. -/
private theorem eventually_coordinateLine_mem_discExterior {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ discExterior) (i : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 (p i), coordinateLine p i t ∈ discExterior := by
  have h := (contDiff_coordinateLine p i).continuous.continuousAt (x := p i)
  rw [ContinuousAt, coordinateLine_self] at h
  exact h (isOpen_discExterior.mem_nhds hp)

/-- Along a coordinate line the squared radius has derivative `2t`. -/
private theorem hasDerivAt_radiusSq_coordinateLine (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (t : ℝ) : HasDerivAt (radiusSq ∘ coordinateLine p i) (2 * t) t := by
  have hform : radiusSq ∘ coordinateLine p i = fun s : ℝ => (radiusSq p - (p i) ^ 2) + s ^ 2 := by
    funext s
    fin_cases i <;> simp [radiusSq] <;> ring
  rw [hform]
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply] using
    (((hasDerivAt_id' t).pow 2).const_add (radiusSq p - (p i) ^ 2))

/-- Along a coordinate line `z²` has derivative `δ_{i2} · 2t`. -/
private theorem hasDerivAt_sq_coordinateLine_two (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (t : ℝ) : HasDerivAt (fun s : ℝ => (coordinateLine p i s 2) ^ 2)
      (axisIndicator i * (2 * t)) t := by
  have hform : (fun s : ℝ => (coordinateLine p i s 2) ^ 2) =
      fun s : ℝ => axisIndicator i * s ^ 2 + ((p 2) ^ 2 - axisIndicator i * (p i) ^ 2) := by
    funext s
    fin_cases i <;> simp [axisIndicator]
  rw [hform]
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply] using
    ((((hasDerivAt_id' t).pow 2).const_mul (axisIndicator i)).add_const
      ((p 2) ^ 2 - axisIndicator i * (p i) ^ 2))

/-- Along a coordinate line, off the closed disc, `ξ²` is differentiable. -/
private theorem hasDerivAt_oblateRadiusSq_coordinateLine {p : EuclideanSpace ℝ (Fin 3)}
    {i : Fin 3} {t : ℝ} (ht : coordinateLine p i t ∈ discExterior) :
    HasDerivAt (oblateRadiusSq ∘ coordinateLine p i)
      (deriv (oblateRadiusSq ∘ coordinateLine p i) t) t := by
  have h := (contDiffAt_oblateRadiusSq ht).comp t (contDiff_coordinateLine p i).contDiffAt
  exact (h.differentiableAt (by decide)).hasDerivAt

/-- Differentiating the quadratic relation along a coordinate line:
`(2ξ² + 1 - r²) ∂ᵢξ² = 2 xᵢ (ξ² + δ_{i2})`. -/
private theorem deriv_oblateRadiusSq_coordinateLine_identity {p : EuclideanSpace ℝ (Fin 3)}
    {i : Fin 3} {t : ℝ} (ht : coordinateLine p i t ∈ discExterior) :
    (2 * (oblateRadiusSq ∘ coordinateLine p i) t + 1 - (radiusSq ∘ coordinateLine p i) t) *
      deriv (oblateRadiusSq ∘ coordinateLine p i) t =
      2 * t * ((oblateRadiusSq ∘ coordinateLine p i) t + axisIndicator i) := by
  have hfd := hasDerivAt_oblateRadiusSq_coordinateLine ht
  have hd := (((hfd.pow 2).add
    (((hasDerivAt_radiusSq_coordinateLine p i t).const_sub 1).fun_mul hfd)).sub
    (hasDerivAt_sq_coordinateLine_two p i t))
  have hzero : (fun s : ℝ => (oblateRadiusSq ∘ coordinateLine p i) s ^ 2 +
      (1 - (radiusSq ∘ coordinateLine p i) s) * (oblateRadiusSq ∘ coordinateLine p i) s -
      (coordinateLine p i s 2) ^ 2) = fun _ => 0 :=
    funext fun s => oblateRadiusSq_quadratic (coordinateLine p i s)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  -- Rewrite the pointwise sum of functions as a lambda, so that `hzero` applies.
  change HasDerivAt (fun s : ℝ => (oblateRadiusSq ∘ coordinateLine p i) s ^ 2 +
      (1 - (radiusSq ∘ coordinateLine p i) s) * (oblateRadiusSq ∘ coordinateLine p i) s -
      (coordinateLine p i s 2) ^ 2) _ t at hd
  rw [hzero] at hd
  linear_combination hd.unique (hasDerivAt_const t (0 : ℝ))

/-- The first derivative `∂ᵢ ξ² = 2 xᵢ (ξ² + δ_{i2}) / √Δ` at the base point. -/
private def oblateRadiusSqFirstDeriv (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : ℝ :=
  2 * p i * (oblateRadiusSq p + axisIndicator i) / _root_.Real.sqrt (discDiscriminant p)

/-- The second derivative
`∂ᵢ² ξ² = (2 (ξ² + δ_{i2}) + 4 xᵢ ∂ᵢξ² - 2 (∂ᵢξ²)²) / √Δ` at the base point. -/
private def oblateRadiusSqSecondDeriv (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : ℝ :=
  (2 * (oblateRadiusSq p + axisIndicator i) + 4 * p i * oblateRadiusSqFirstDeriv p i -
    2 * (oblateRadiusSqFirstDeriv p i) ^ 2) / _root_.Real.sqrt (discDiscriminant p)

/-- The first coordinate derivative of `ξ²` off the closed disc. -/
private theorem deriv_oblateRadiusSq_coordinateLine {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ discExterior) (i : Fin 3) :
    deriv (oblateRadiusSq ∘ coordinateLine p i) (p i) = oblateRadiusSqFirstDeriv p i := by
  have h := deriv_oblateRadiusSq_coordinateLine_identity (i := i) (t := p i)
    ((coordinateLine_self p i).symm ▸ hp)
  simp only [Function.comp_apply, coordinateLine_self, two_mul_oblateRadiusSq_add_one_sub] at h
  rw [oblateRadiusSqFirstDeriv,
    eq_div_iff (_root_.Real.sqrt_pos.mpr (discDiscriminant_pos hp)).ne']
  linear_combination h

/-- Off the closed disc, `∂ᵢ ξ²` is differentiable along the coordinate line. -/
private theorem hasDerivAt_deriv_oblateRadiusSq_coordinateLine {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ discExterior) (i : Fin 3) :
    HasDerivAt (deriv (oblateRadiusSq ∘ coordinateLine p i))
      (deriv (deriv (oblateRadiusSq ∘ coordinateLine p i)) (p i)) (p i) :=
  ((((contDiffAt_oblateRadiusSq ((coordinateLine_self p i).symm ▸ hp)).comp (p i)
    (contDiff_coordinateLine p i).contDiffAt).derivWithin (m := 1) (by decide)).differentiableAt
    (by decide)).hasDerivAt

/-- The second coordinate derivative of `ξ²` off the closed disc. -/
private theorem deriv_deriv_oblateRadiusSq_coordinateLine {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ discExterior) (i : Fin 3) :
    deriv (deriv (oblateRadiusSq ∘ coordinateLine p i)) (p i) =
      oblateRadiusSqSecondDeriv p i := by
  have hfd := hasDerivAt_oblateRadiusSq_coordinateLine (i := i) (t := p i)
    ((coordinateLine_self p i).symm ▸ hp)
  have hleft := ((((hfd.const_mul 2).add_const 1).sub
    (hasDerivAt_radiusSq_coordinateLine p i (p i))).fun_mul
    (hasDerivAt_deriv_oblateRadiusSq_coordinateLine hp i))
  have hright := (((hasDerivAt_id' (p i)).const_mul 2).fun_mul (hfd.add_const (axisIndicator i)))
  have h := hleft.unique (hright.congr_of_eventuallyEq
    ((eventually_coordinateLine_mem_discExterior hp i).mono
      fun t ht => deriv_oblateRadiusSq_coordinateLine_identity ht))
  simp only [Pi.sub_apply, Function.comp_apply, coordinateLine_self,
    deriv_oblateRadiusSq_coordinateLine hp] at h
  rw [oblateRadiusSqSecondDeriv,
    eq_div_iff (_root_.Real.sqrt_pos.mpr (discDiscriminant_pos hp)).ne',
    ← two_mul_oblateRadiusSq_add_one_sub]
  linear_combination h

/-- The second derivative of the potential along the `i`th coordinate line, by the chain rule
`(Φ ∘ ξ²)'' = Φ''(ξ²) (∂ᵢξ²)² + Φ'(ξ²) ∂ᵢ²ξ²`. -/
private theorem deriv_deriv_conductingDiscPotential_coordinateLine
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ discExterior) (i : Fin 3) :
    deriv (deriv (conductingDiscPotential ∘ coordinateLine p i)) (p i) =
      (3 * oblateRadiusSq p + 1) / (2 * _root_.Real.pi * _root_.Real.sqrt (oblateRadiusSq p) *
        oblateRadiusSq p * (1 + oblateRadiusSq p) ^ 2) * (oblateRadiusSqFirstDeriv p i) ^ 2 +
        discProfileDeriv (oblateRadiusSq p) * oblateRadiusSqSecondDeriv p i := by
  have hp' : coordinateLine p i (p i) ∈ discExterior := (coordinateLine_self p i).symm ▸ hp
  have hcomp (t : ℝ) (ht : coordinateLine p i t ∈ discExterior) :
      HasDerivAt (conductingDiscPotential ∘ coordinateLine p i)
        (discProfileDeriv ((oblateRadiusSq ∘ coordinateLine p i) t) *
          deriv (oblateRadiusSq ∘ coordinateLine p i) t) t := by
    rw [conductingDiscPotential_eq_comp]
    exact (hasDerivAt_discProfile (oblateRadiusSq_pos ht)).comp t
      (hasDerivAt_oblateRadiusSq_coordinateLine ht)
  have hev : deriv (conductingDiscPotential ∘ coordinateLine p i) =ᶠ[𝓝 (p i)]
      fun t => discProfileDeriv ((oblateRadiusSq ∘ coordinateLine p i) t) *
        deriv (oblateRadiusSq ∘ coordinateLine p i) t :=
    (eventually_coordinateLine_mem_discExterior hp i).mono fun t ht => (hcomp t ht).deriv
  rw [hev.deriv_eq]
  have hv := (hasDerivAt_discProfileDeriv (oblateRadiusSq_pos hp')).comp (p i)
    (hasDerivAt_oblateRadiusSq_coordinateLine hp')
  have h := (hv.fun_mul (hasDerivAt_deriv_oblateRadiusSq_coordinateLine hp i)).deriv
  simp only [Function.comp_apply, coordinateLine_self, deriv_oblateRadiusSq_coordinateLine hp,
    deriv_deriv_oblateRadiusSq_coordinateLine hp] at h
  refine h.trans ?_
  ring

/-- The quadratic relation evaluates `∑ᵢ xᵢ ∂ᵢξ² = 2ξ²(ξ² + 1)/√Δ`. -/
private theorem sum_mul_oblateRadiusSqFirstDeriv {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ discExterior) :
    ∑ i : Fin 3, p i * oblateRadiusSqFirstDeriv p i =
      2 * oblateRadiusSq p * (oblateRadiusSq p + 1) / _root_.Real.sqrt (discDiscriminant p) := by
  have ht := _root_.Real.sqrt_pos.mpr (discDiscriminant_pos hp)
  have he := oblateRadiusSq_quadratic p
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [Fin.sum_univ_three, oblateRadiusSqFirstDeriv, axisIndicator, h02, h12, ite_false,
    ite_true, add_zero]
  generalize oblateRadiusSq p = U at he ⊢
  generalize _root_.Real.sqrt (discDiscriminant p) = T at ht ⊢
  field_simp [ht.ne']
  unfold radiusSq at he
  linear_combination -he

/-- The quadratic relation evaluates `∑ᵢ (∂ᵢξ²)² = 4ξ²(ξ² + 1)/√Δ`. -/
private theorem sum_sq_oblateRadiusSqFirstDeriv {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ discExterior) :
    ∑ i : Fin 3, (oblateRadiusSqFirstDeriv p i) ^ 2 =
      4 * oblateRadiusSq p * (oblateRadiusSq p + 1) / _root_.Real.sqrt (discDiscriminant p) := by
  have ht := _root_.Real.sqrt_pos.mpr (discDiscriminant_pos hp)
  have he := oblateRadiusSq_quadratic p
  have hτ := two_mul_oblateRadiusSq_add_one_sub p
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [Fin.sum_univ_three, oblateRadiusSqFirstDeriv, axisIndicator, h02, h12, ite_false,
    ite_true, add_zero]
  generalize oblateRadiusSq p = U at he hτ ⊢
  generalize _root_.Real.sqrt (discDiscriminant p) = T at ht hτ ⊢
  field_simp [ht.ne']
  rw [← hτ]
  unfold radiusSq at he ⊢
  linear_combination -(4 : ℝ) * (2 * U + 1) * he

/-- The trace of the second derivatives: `∑ᵢ ∂ᵢ²ξ² = (6ξ² + 2)/√Δ`. -/
private theorem sum_oblateRadiusSqSecondDeriv {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ discExterior) :
    ∑ i : Fin 3, oblateRadiusSqSecondDeriv p i =
      (6 * oblateRadiusSq p + 2) / _root_.Real.sqrt (discDiscriminant p) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [oblateRadiusSqSecondDeriv, mul_assoc (4 : ℝ), ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_mul_oblateRadiusSqFirstDeriv hp, sum_sq_oblateRadiusSqFirstDeriv hp]
  simp only [Fin.sum_univ_three, axisIndicator, h02, h12, ite_false, ite_true, add_zero]
  ring

/-- Harmonicity away from the closed conducting disc, Temme Exercise 10.3. -/
theorem laplacian_conductingDiscPotential {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 ≠ 0 ∨ 1 < (p 0) ^ 2 + (p 1) ^ 2) :
    laplacian conductingDiscPotential p = 0 := by
  have hpE : p ∈ discExterior := hp
  have hq := oblateRadiusSq_pos hpE
  have ht := _root_.Real.sqrt_pos.mpr (discDiscriminant_pos hpE)
  rw [laplacian_eq_sum_second_coordinateLine _ _ (contDiffAt_conductingDiscPotential hpE)]
  simp_rw [deriv_deriv_conductingDiscPotential_coordinateLine hpE]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sq_oblateRadiusSqFirstDeriv hpE, sum_oblateRadiusSqSecondDeriv hpE, discProfileDeriv]
  generalize oblateRadiusSq p = U at hq ⊢
  generalize _root_.Real.sqrt (discDiscriminant p) = T at ht ⊢
  field_simp [Real.pi_ne_zero, ht.ne', hq.ne', (_root_.Real.sqrt_pos.mpr hq).ne',
    show 1 + U ≠ 0 by positivity]
  ring

/-- The potential has value one on the entire closed disc, Temme Exercise 10.3. -/
theorem conductingDiscPotential_eq_one {p : EuclideanSpace ℝ (Fin 3)}
    (hz : p 2 = 0) (hr : (p 0) ^ 2 + (p 1) ^ 2 ≤ 1) :
    conductingDiscPotential p = 1 := by
  rw [conductingDiscPotential_def, conductingDiscCoordinate_def]
  simp only [hz, zero_pow (by decide : 2 ≠ 0), add_zero]
  have hrad : (1 + p 0 ^ 2 + p 1 ^ 2) ^ 2 - 4 * (p 0 ^ 2 + p 1 ^ 2) =
      (1 - (p 0 ^ 2 + p 1 ^ 2)) ^ 2 := by ring
  rw [hrad, _root_.Real.sqrt_sq (sub_nonneg.mpr hr)]
  have heq : (1 + p 0 ^ 2 + p 1 ^ 2 + (1 - (p 0 ^ 2 + p 1 ^ 2))) / 2 - 1 = 0 := by
    ring
  rw [heq]
  simp

/-- The potential vanishes at spatial infinity, Temme Exercise 10.3. -/
theorem tendsto_conductingDiscPotential :
    Tendsto conductingDiscPotential (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  have hn := tendsto_norm_cocompact_atTop
    (E := EuclideanSpace ℝ (Fin 3))
  have hs : Tendsto (fun p : EuclideanSpace ℝ (Fin 3) => (1 + ‖p‖ ^ 2) / 2 - 1)
      (cocompact (EuclideanSpace ℝ (Fin 3))) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have hpow := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp hn
    filter_upwards [tendsto_atTop.1 hpow (2 * b + 1)] with p hp
    dsimp only [Function.comp_apply] at hp
    linarith
  have hc : Tendsto conductingDiscCoordinate (cocompact (EuclideanSpace ℝ (Fin 3))) atTop := by
    refine tendsto_atTop_mono' _ (Eventually.of_forall fun p => ?_)
      (_root_.Real.tendsto_sqrt_atTop.comp hs)
    simp only [Function.comp_apply, conductingDiscCoordinate_def, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    apply _root_.Real.sqrt_le_sqrt
    linarith [_root_.Real.sqrt_nonneg
      ((1 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ^ 2 - 4 * (p 0 ^ 2 + p 1 ^ 2))]
  have ha := (_root_.Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hc
  have h := (ha.const_mul (2 / _root_.Real.pi)).const_sub 1
  have he : (1 - 2 / _root_.Real.pi * (_root_.Real.pi / 2) : ℝ) = 0 := by
    field_simp [_root_.Real.pi_ne_zero]
    simp
  rwa [he] at h

/-- The exterior equatorial value of the potential, Temme Exercise 10.3. -/
theorem conductingDiscPotential_plane {r : ℝ} (hr : 1 < r) :
    conductingDiscPotential (WithLp.toLp 2 ![r, 0, 0]) =
      2 / _root_.Real.pi * _root_.Real.arcsin (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  have hrad : (1 + r ^ 2) ^ 2 - 4 * r ^ 2 = (r ^ 2 - 1) ^ 2 := by ring
  have hs : (1 + r ^ 2 + (r ^ 2 - 1)) / 2 - 1 = r ^ 2 - 1 := by ring
  have hcoord : conductingDiscCoordinate (WithLp.toLp 2 ![r, 0, 0]) =
      _root_.Real.sqrt (r ^ 2 - 1) := by
    rw [conductingDiscCoordinate_def]
    norm_num
    rw [hrad, _root_.Real.sqrt_sq hr2.le, hs]
  rw [conductingDiscPotential_def, hcoord]
  have hroot := _root_.Real.sqrt_pos.2 hr2
  have harg : (_root_.Real.sqrt (r ^ 2 - 1))⁻¹ /
      _root_.Real.sqrt (1 + ((_root_.Real.sqrt (r ^ 2 - 1))⁻¹) ^ 2) = 1 / r := by
    have hinside : 1 + ((_root_.Real.sqrt (r ^ 2 - 1))⁻¹) ^ 2 =
        r ^ 2 / (r ^ 2 - 1) := by
      rw [inv_pow, _root_.Real.sq_sqrt hr2.le]
      field_simp
      ring
    rw [hinside, _root_.Real.sqrt_div (sq_nonneg r), _root_.Real.sqrt_sq hr0.le]
    field_simp [hr0.ne', hroot.ne']
  have he := _root_.Real.arctan_inv_of_pos hroot
  rw [_root_.Real.arctan_eq_arcsin, harg] at he
  rw [he]
  field_simp [_root_.Real.pi_ne_zero]

/-- The upper one-sided normal flux on the open disc,
Temme Exercise 10.3. -/
theorem hasDerivWithinAt_conductingDiscPotential_normal {x y : ℝ}
    (h : x ^ 2 + y ^ 2 < 1) :
    HasDerivWithinAt (fun z : ℝ => conductingDiscPotential (WithLp.toLp 2 ![x, y, z]))
      (-2 / (_root_.Real.pi * _root_.Real.sqrt (1 - x ^ 2 - y ^ 2))) (Ici 0) 0 := by
  let ρ := x ^ 2 + y ^ 2
  let s := fun z : ℝ => 1 + ρ + z ^ 2
  let D := fun z : ℝ => s z ^ 2 - 4 * ρ
  let d := fun z : ℝ => _root_.Real.sqrt (D z) - s z + 2
  let C := fun z : ℝ => _root_.Real.sqrt (2 / d z)
  have hρ : 0 < 1 - ρ := sub_pos.mpr h
  have hD₀ : D 0 = (1 - ρ) ^ 2 := by dsimp [D, s]; ring
  have hD₀pos : 0 < D 0 := hD₀ ▸ (by positivity)
  have hd₀ : d 0 = 2 * (1 - ρ) := by
    simp only [d, hD₀, _root_.Real.sqrt_sq hρ.le, s, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero]
    ring
  have hd₀pos : 0 < d 0 := by rw [hd₀]; positivity
  have hdiv₀ : 0 < 2 / d 0 := div_pos (by norm_num) hd₀pos
  have hDs : DifferentiableAt ℝ D 0 := by unfold D s; fun_prop
  have hs : DifferentiableAt ℝ s 0 := by unfold s; fun_prop
  have hsd := ((_root_.Real.hasDerivAt_sqrt hD₀pos.ne').comp 0 hDs.hasDerivAt).differentiableAt
  have hd : DifferentiableAt ℝ d 0 := (hsd.sub hs).add (differentiableAt_const (c := 2))
  have hdiv : DifferentiableAt ℝ (fun z => 2 / d z) 0 :=
    (differentiableAt_const (c := 2)).div hd hd₀pos.ne'
  have hC : DifferentiableAt ℝ C 0 :=
    ((_root_.Real.hasDerivAt_sqrt hdiv₀.ne').comp 0 hdiv.hasDerivAt).differentiableAt
  have hproduct : HasDerivAt (fun z : ℝ => z * C z) (C 0) 0 := by
    have hstep := (hasDerivAt_id' (0 : ℝ)).fun_mul hC.hasDerivAt
    simpa only [one_mul, zero_mul, add_zero] using hstep
  have hc₀ : C 0 = (_root_.Real.sqrt (1 - ρ))⁻¹ := by
    have he : (2 : ℝ) / (2 * (1 - ρ)) = (1 - ρ)⁻¹ := by
      rw [div_mul_eq_div_div]
      norm_num
    dsimp only [C]
    rw [hd₀, he, _root_.Real.sqrt_inv]
  have harg := (_root_.Real.hasDerivAt_arctan (0 * C 0)).comp 0 hproduct
  have hv := (harg.const_mul (2 / _root_.Real.pi)).const_sub 1
  have hv' : HasDerivAt
      (fun z : ℝ => 1 - 2 / _root_.Real.pi * _root_.Real.arctan (z * C z))
      (-2 / (_root_.Real.pi * _root_.Real.sqrt (1 - x ^ 2 - y ^ 2))) 0 := by
    have he : -(2 / _root_.Real.pi * (1 / (1 + (0 * C 0) ^ 2) * C 0)) =
        -2 / (_root_.Real.pi * _root_.Real.sqrt (1 - x ^ 2 - y ^ 2)) := by
      rw [hc₀, show 1 - x ^ 2 - y ^ 2 = 1 - ρ by unfold ρ; ring]
      simp only [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, div_one, one_mul,
        div_mul_eq_div_div]
      ring
    simpa only [Function.comp_apply, he] using hv
  refine hv'.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
  have hD : Continuous D := by unfold D s; fun_prop
  have hD' : ∀ᶠ z : ℝ in 𝓝[Ici 0] 0, 0 < D z :=
    (ContinuousAt.eventually_lt continuousAt_const hD.continuousAt hD₀pos).filter_mono
      nhdsWithin_le_nhds
  have hd' : ∀ᶠ z : ℝ in 𝓝[Ici 0] 0, 0 < d z :=
    (ContinuousAt.eventually_lt continuousAt_const hd.continuousAt hd₀pos).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hD', hd'] with z hz hDz hdz
  have heq : (s z + _root_.Real.sqrt (D z)) / 2 - 1 = z ^ 2 * (2 / d z) := by
    field_simp [hdz.ne']
    have hsq := _root_.Real.sq_sqrt hDz.le
    dsimp [d] at *
    calc
      (s z + _root_.Real.sqrt (D z) - 2) * (_root_.Real.sqrt (D z) - s z + 2) =
          _root_.Real.sqrt (D z) ^ 2 - (s z - 2) ^ 2 := by ring
      _ = 2 ^ 2 * z ^ 2 := by rw [hsq]; unfold D s; ring
  have hcoord : conductingDiscCoordinate (WithLp.toLp 2 ![x, y, z]) = z * C z := by
    rw [conductingDiscCoordinate_def]
    have hform : 1 + x ^ 2 + y ^ 2 + z ^ 2 = s z := by unfold s ρ; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hform]
    rw [heq, _root_.Real.sqrt_mul (sq_nonneg z), _root_.Real.sqrt_sq hz]
  rw [conductingDiscPotential_def, hcoord]

end DLMF.WaveEquation.Real
