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

/-- The exterior of the closed conducting disc is open. -/
private theorem isOpen_conductingDiscExterior :
    IsOpen {p : EuclideanSpace ℝ (Fin 3) | p 2 ≠ 0 ∨ 1 < (p 0) ^ 2 + (p 1) ^ 2} := by
  have hz : Continuous (fun p : EuclideanSpace ℝ (Fin 3) => p 2) := by fun_prop
  have hr : Continuous (fun p : EuclideanSpace ℝ (Fin 3) => (p 0) ^ 2 + (p 1) ^ 2) := by
    fun_prop
  exact (isOpen_ne_fun hz continuous_const).union (isOpen_lt continuous_const hr)

/-- Harmonicity away from the closed conducting disc, Temme Exercise 10.3. -/
theorem laplacian_conductingDiscPotential {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 ≠ 0 ∨ 1 < (p 0) ^ 2 + (p 1) ^ 2) :
    laplacian conductingDiscPotential p = 0 := by
  let r := fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2
  let D := fun q : EuclideanSpace ℝ (Fin 3) => (r q - 1) ^ 2 + 4 * (q 2) ^ 2
  let u := fun q : EuclideanSpace ℝ (Fin 3) => (r q - 1 + _root_.Real.sqrt (D q)) / 2
  let τ := fun q : EuclideanSpace ℝ (Fin 3) => 2 * u q + 1 - r q
  let E := {q : EuclideanSpace ℝ (Fin 3) | q 2 ≠ 0 ∨ 1 < (q 0) ^ 2 + (q 1) ^ 2}
  have hpE : p ∈ E := hp
  have hcoord (i : Fin 3) : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3) => q i) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) i).contDiff
  have hr : ContDiff ℝ 2 r := by unfold r; fun_prop
  have hD : ContDiff ℝ 2 D := by unfold D; fun_prop
  have hDpos (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ E) : 0 < D q := by
    dsimp only [D]
    rcases hq with hz | hrq
    · positivity
    · have h : 0 < r q - 1 := by unfold r; linarith [sq_nonneg (q 2)]
      positivity
  have hτ (q : EuclideanSpace ℝ (Fin 3)) : τ q = _root_.Real.sqrt (D q) := by
    dsimp only [τ, u]
    ring
  have hτpos (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ E) : 0 < τ q :=
    hτ q ▸ _root_.Real.sqrt_pos.mpr (hDpos q hq)
  -- The squared oblate radius is a root of a quadratic at every point.
  have heq (q : EuclideanSpace ℝ (Fin 3)) : u q ^ 2 + (1 - r q) * u q - (q 2) ^ 2 = 0 := by
    have hsq := _root_.Real.sq_sqrt (show 0 ≤ D q from by unfold D; positivity)
    dsimp only [u]
    linear_combination hsq / 4
  have hupos (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ E) : 0 < u q := by
    have hroot := _root_.Real.sqrt_pos.mpr (hDpos q hq)
    by_cases hrq : 1 ≤ r q
    · dsimp only [u]
      linarith
    · have hqz : q 2 ≠ 0 := by
        rcases hq with h | h
        · exact h
        · exfalso
          apply hrq
          unfold r
          linarith [sq_nonneg (q 2)]
      have hs := _root_.Real.sq_sqrt (le_of_lt (hDpos q hq))
      dsimp only [D] at hs
      have hlt : 1 - r q < _root_.Real.sqrt (D q) := by
        by_contra! hle
        have hsq := pow_le_pow_left₀ hroot.le hle 2
        nlinarith [sq_pos_of_ne_zero hqz]
      dsimp only [u]
      linarith
  have hu (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ E) : ContDiffAt ℝ 2 u q := by
    have hsq := (_root_.Real.contDiffAt_sqrt (hDpos q hq).ne').comp q hD.contDiffAt
    exact (((hr.contDiffAt.sub contDiffAt_const).add hsq).div_const 2)
  let Φ := fun v : ℝ => 1 - 2 / _root_.Real.pi * _root_.Real.arctan (_root_.Real.sqrt v)
  let dΦ := fun v : ℝ => -(1 / _root_.Real.pi) / (_root_.Real.sqrt v * (1 + v))
  have hΦ (v : ℝ) (hv : 0 < v) : HasDerivAt Φ (dΦ v) v := by
    have hx := (_root_.Real.hasDerivAt_arctan (_root_.Real.sqrt v)).comp v
      (_root_.Real.hasDerivAt_sqrt hv.ne')
    refine ((hx.const_mul _).const_sub 1).congr_deriv ?_
    dsimp only [dΦ]
    rw [_root_.Real.sq_sqrt hv.le]
    field_simp [Real.pi_ne_zero, (_root_.Real.sqrt_pos.mpr hv).ne', show 1 + v ≠ 0 by positivity]
  have hΦ₂ (v : ℝ) (hv : 0 < v) : HasDerivAt dΦ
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
  have hpot : conductingDiscPotential = Φ ∘ u := by
    funext q
    have harg : ((1 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) ^ 2 - 4 * (q 0 ^ 2 + q 1 ^ 2)) =
        D q := by dsimp [D, r]; ring
    have hbase : ((1 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) + _root_.Real.sqrt (D q)) / 2 - 1 =
        u q := by dsimp [u, r]; ring
    simp only [conductingDiscPotential_def, conductingDiscCoordinate_def, Φ, Function.comp_apply,
      harg, hbase]
  have hPu : ContDiffAt ℝ 2 conductingDiscPotential p := by
    rw [hpot]
    have hA : ContDiffAt ℝ 2 (fun v => _root_.Real.arctan (_root_.Real.sqrt v)) (u p) :=
      _root_.Real.contDiff_arctan.contDiffAt.comp _ (_root_.Real.contDiffAt_sqrt (hupos p hpE).ne')
    have hΦc : ContDiffAt ℝ 2 Φ (u p) :=
      contDiffAt_const.sub ((contDiffAt_const (c := 2 / _root_.Real.pi)).mul hA)
    exact hΦc.comp p (hu p hpE)
  -- The first and second coordinate derivatives of the squared radius.
  let δ := fun i : Fin 3 => if i = 2 then (1 : ℝ) else 0
  let β := fun i : Fin 3 => (2 * p i * (u p + δ i)) / τ p
  let ζ := fun i : Fin 3 => (2 * (u p + δ i) + 4 * p i * β i - 2 * (β i) ^ 2) / τ p
  have hterm (i : Fin 3) : deriv (deriv (conductingDiscPotential ∘ coordinateLine p i)) (p i) =
      (3 * u p + 1) / (2 * _root_.Real.pi * _root_.Real.sqrt (u p) * u p * (1 + u p) ^ 2) *
        (β i) ^ 2 + dΦ (u p) * ζ i := by
    let l := coordinateLine p i
    let f := u ∘ l
    let g := r ∘ l
    let w := fun t : ℝ => (l t 2) ^ 2
    have hl : ContDiff ℝ 2 l := by
      unfold l coordinateLine
      fun_prop
    have hlp : l (p i) = p := coordinateLine_self p i
    have hev : ∀ᶠ t : ℝ in 𝓝 (p i), l t ∈ E := by
      have h := hl.continuous.continuousAt (x := p i)
      rw [ContinuousAt, hlp] at h
      exact h (isOpen_conductingDiscExterior.mem_nhds hpE)
    have hfc (t : ℝ) (ht : l t ∈ E) : ContDiffAt ℝ 2 f t :=
      (hu (l t) ht).comp t hl.contDiffAt
    have hgr (t : ℝ) : HasDerivAt g (2 * t) t := by
      have hform : g = fun s : ℝ => (r p - (p i) ^ 2) + s ^ 2 := by
        funext s
        fin_cases i <;> simp [g, l, r] <;> ring
      rw [hform]
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply] using
        (((hasDerivAt_id' t).pow 2).const_add (r p - (p i) ^ 2))
    have hwr (t : ℝ) : HasDerivAt w (δ i * (2 * t)) t := by
      have hform : w = fun s : ℝ => δ i * s ^ 2 + ((p 2) ^ 2 - δ i * (p i) ^ 2) := by
        funext s
        fin_cases i <;> simp [w, l, δ]
      rw [hform]
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply] using
        ((((hasDerivAt_id' t).pow 2).const_mul (δ i)).add_const ((p 2) ^ 2 - δ i * (p i) ^ 2))
    have hfd (t : ℝ) (ht : l t ∈ E) : HasDerivAt f (deriv f t) t :=
      ((hfc t ht).differentiableAt (by decide)).hasDerivAt
    have hfd_eq (t : ℝ) (ht : l t ∈ E) :
        (2 * f t + 1 - g t) * deriv f t = 2 * t * (f t + δ i) := by
      have hd := (((hfd t ht).pow 2).add (((hgr t).const_sub 1).fun_mul (hfd t ht))).sub (hwr t)
      have hzero : (fun s : ℝ => f s ^ 2 + (1 - g s) * f s - w s) = fun _ => 0 :=
        funext fun s => heq (l s)
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
      change HasDerivAt (fun s : ℝ => f s ^ 2 + (1 - g s) * f s - w s) _ t at hd
      rw [hzero] at hd
      linear_combination hd.unique (hasDerivAt_const t (0 : ℝ))
    have hfp : f (p i) = u p := congrArg u hlp
    have hgp : g (p i) = r p := congrArg r hlp
    have hfp' : deriv f (p i) = β i := by
      have h := hfd_eq (p i) (hlp.symm ▸ hpE)
      rw [hfp, hgp] at h
      exact (eq_div_iff (hτpos p hpE).ne').mpr (by simpa only [τ, mul_comm] using h)
    have hf'' : HasDerivAt (deriv f) (deriv (deriv f) (p i)) (p i) :=
      (((hfc (p i) (hlp.symm ▸ hpE)).derivWithin (m := 1) (by decide)).differentiableAt
        (by decide)).hasDerivAt
    have hf₂ : deriv (deriv f) (p i) = ζ i := by
      have hleft := ((((hfd (p i) (hlp.symm ▸ hpE)).const_mul 2).add_const 1).sub
        (hgr (p i))).fun_mul hf''
      have hright := (((hasDerivAt_id' (p i)).const_mul 2).fun_mul
        ((hfd (p i) (hlp.symm ▸ hpE)).add_const (δ i)))
      have h := hleft.unique (hright.congr_of_eventuallyEq
        (hev.mono fun t ht => hfd_eq t ht))
      simp only [Pi.sub_apply, hfp, hgp, hfp'] at h
      apply (eq_div_iff (hτpos p hpE).ne').mpr
      dsimp only [τ]
      linear_combination h
    have hcomp (t : ℝ) (ht : l t ∈ E) :
        HasDerivAt (conductingDiscPotential ∘ l) (dΦ (f t) * deriv f t) t := by
      rw [hpot]
      exact (hΦ (f t) (hupos (l t) ht)).comp t (hfd t ht)
    have hev₂ : deriv (conductingDiscPotential ∘ l) =ᶠ[𝓝 (p i)]
        fun t => dΦ (f t) * deriv f t := hev.mono fun t ht => (hcomp t ht).deriv
    change deriv (deriv (conductingDiscPotential ∘ l)) (p i) = _
    rw [hev₂.deriv_eq]
    have hv := (hΦ₂ (f (p i)) (hupos _ (hlp.symm ▸ hpE))).comp (p i)
      (hfd (p i) (hlp.symm ▸ hpE))
    have h := (hv.fun_mul hf'').deriv
    simp only [Function.comp_apply, hfp, hfp', hf₂] at h
    rw [h]
    ring
  have ht := hτpos p hpE
  have hq := hupos p hpE
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  -- The quadratic relation evaluates the two sums in the chain rule for the trace.
  have hβ : ∑ i : Fin 3, p i * β i = 2 * u p * (u p + 1) / τ p := by
    simp only [Fin.sum_univ_three, β, δ, h02, h12, ite_false, ite_true, add_zero]
    have he := heq p
    generalize u p = U at he ⊢
    generalize τ p = T at ht ⊢
    field_simp [ht.ne']
    dsimp only [r] at he
    linear_combination -he
  have hβ₂ : ∑ i : Fin 3, (β i) ^ 2 = 4 * u p * (u p + 1) / τ p := by
    simp only [Fin.sum_univ_three, β, δ, h02, h12, ite_false, ite_true, add_zero]
    have he := heq p
    have hτ' : τ p = 2 * u p + 1 - r p := rfl
    generalize u p = U at he hτ' ⊢
    generalize τ p = T at ht hτ' ⊢
    field_simp [ht.ne']
    rw [hτ']
    dsimp only [r] at he ⊢
    linear_combination -(4 : ℝ) * (2 * U + 1) * he
  have hζ : ∑ i : Fin 3, ζ i = (6 * u p + 2) / τ p := by
    simp only [ζ, mul_assoc (4 : ℝ), ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, hβ, hβ₂]
    simp only [Fin.sum_univ_three, δ, h02, h12, ite_false, ite_true, add_zero]
    ring
  rw [laplacian_eq_sum_second_coordinateLine _ _ hPu]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hβ₂, hζ]
  dsimp only [dΦ]
  generalize u p = U at hq ⊢
  generalize τ p = T at ht ⊢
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
    have hstep := (hasDerivAt_id' (0 : ℝ)).mul hC.hasDerivAt
    change HasDerivAt (fun z : ℝ => z * C z) (1 * C 0 + 0 * deriv C 0) 0 at hstep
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
    change _root_.Real.sqrt ((s z + _root_.Real.sqrt (D z)) / 2 - 1) = z * C z
    rw [heq, _root_.Real.sqrt_mul (sq_nonneg z), _root_.Real.sqrt_sq hz]
  rw [conductingDiscPotential_def, hcoord]

end DLMF.WaveEquation.Real
