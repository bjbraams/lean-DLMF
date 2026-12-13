/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Symmetric
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.EllipticIntegrals.SymmetricPrincipalValue
import DLMF.EllipticIntegrals.SymmetricRelations.SpecialFunctionConnections
import DLMF.Elliptic.SpecialValues
import DLMF.EllipticIntegrals.SpecialCases.ThirdKindAndPrincipalValues
import DLMFMathlib.Analysis.Integral.PrincipalValueExcision
import DLMF.EllipticIntegrals.SymmetricLegendreConnection
import DLMF.EllipticIntegrals.LegendreIdentities
import DLMF.EllipticIntegrals.SymmetricBounds
import Carlson.Elliptic.Addition
import DLMF.EllipticIntegrals.Basic.SymmetricProperties

/-!
# Special cases of the symmetric integrals (DLMF §19.20(i)–(iii))

Special cases of `R_F`, `R_G` and `R_J`.

## Main results

* `symmetricEllipticRF_self`, `symmetricEllipticRF_smul`, `symmetricEllipticRF_self_right`,
  `symmetricEllipticRF_zero_self`, `not_integrableOn_symmetricEllipticRF_zero_zero`: special cases
  of `R_F` (DLMF 19.20.1).
* `lemniscate_first_symmetricEllipticRF`: the first lemniscate constant (DLMF 19.20.2).
* `symmetricEllipticRF_lemniscatic`, `symmetricEllipticRF_lemniscatic_complex`: the lemniscatic
  case (DLMF 19.20.3).
* `symmetricEllipticRG_self`, `symmetricEllipticRG_smul`, `symmetricEllipticRG_zero_self`,
  `two_mul_symmetricEllipticRG_self_right`: special cases of `R_G` (DLMF 19.20.4, 19.20.5).
* `symmetricEllipticRJ_self`, `symmetricEllipticRJ_smul`, `symmetricEllipticRJ_self_self_self_eq`,
  `symmetricEllipticRJ_zero_self_self`, `symmetricEllipticRJ_self_right_eq`: special cases of
  `R_J` (DLMF 19.20.6, 19.20.8).

## Implementation notes

Homogeneity is stated for real `λ > 0` (for complex `λ` see `symmetricEllipticR_mul`). "`= ∞`" is
formalized as non-integrability of the defining integrand. Decimal values of the lemniscate
constants (19.20.2), (19.20.22) are excluded as numerical.

The lemniscatic formulas follow from a quadratic transformation of `R` at three arguments in
arithmetic progression. Its real form uses the exact positive-ray substitution
`u = t² + (x + y)t`; the complex form uses the identity theorem
`Carlson.TwoVariable.eqOn_rightHalfPlane₂_of_real` from `lean-codes`.

**Domain corrections.** The lemniscatic cases (19.20.3), (19.20.23) are stated for real
positive `x, y`, and in corrected complex forms for `ℜ x, ℜ y > 0`; with arbitrary complex
arguments they fail without a branch condition (numerically, at `x = -1 + 0.3i`, `y = 2 + i`
the two sides differ by a factor `-i`).

## References

* NIST DLMF §19.20.

-/

public noncomputable section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Real Topology

namespace DLMF.EllipticIntegrals

/-- For `l > 0` and `x ∈ ℂ \ (-∞, 0]`, `arg l + arg x ∈ (-π, π)`. -/
private lemma arg_ofReal_add_arg_mem_Ioo {l : ℝ} (hl : 0 < l) {x : ℂ} (hx : x ∈ slitPlane) :
    arg (l : ℂ) + arg x ∈ Ioo (-π) π := by
  rw [arg_ofReal_of_nonneg hl.le, zero_add]
  exact ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp hx).1⟩

/-- Homogeneity of `R_{-a}(b; z)` under a positive real scaling (DLMF 19.16.10):
`R_{-a}(b; lz) = l^{-a} R_{-a}(b; z)` for `l > 0`. -/
private lemma symmetricEllipticR_ofReal_mul {ι : Type*} [Fintype ι] (a : ℂ) (b : ι → ℂ)
    {l : ℝ} (hl : 0 < l)
    {z : ι → ℂ} (hz : z ∈ Carlson.carlsonRSlitDomain) :
    symmetricEllipticR a b (fun i => (l : ℂ) * z i) = (l : ℂ) ^ (-a) * symmetricEllipticR a b z :=
  symmetricEllipticR_mul a b hz (ofReal_mem_slitPlane.mpr hl) fun i =>
      arg_ofReal_add_arg_mem_Ioo hl (hz i)

/-- Squaring the translated radial variable gives the quadratic integral substitution
for three arguments in arithmetic progression. -/
lemma integral_cpow_arithmetic_progression_quadratic {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let m := (x + y) / 2
    (∫ u in Ioi (0 : ℝ), (((u + m ^ 2 : ℝ) : ℂ) ^ (((-(a + 1) / 2 : ℝ) : ℂ)) *
      ((u + x * y : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ))) =
    2 * ∫ t in Ioi (0 : ℝ), ((t + x : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) *
      ((t + y : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) * ((t + m : ℝ) : ℂ) ^ ((-a : ℝ) : ℂ) := by
  intro m
  have hm : 0 < m := by dsimp only [m]; positivity
  let g : ℝ → ℝ := fun t => t ^ 2 + 2 * m * t
  have hmono : StrictMonoOn g (Ioi 0) := by
    intro s hs t ht hst
    change 0 < s at hs
    change 0 < t at ht
    dsimp only [g]
    nlinarith
  have himg : g '' Ioi 0 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 0 < g t
      change 0 < t at ht
      dsimp only [g]
      positivity
    · intro hu
      change 0 < u at hu
      let t := Real.sqrt (u + m ^ 2) - m
      have hsq : Real.sqrt (u + m ^ 2) ^ 2 = u + m ^ 2 := Real.sq_sqrt (by positivity)
      have ht : 0 < t := by dsimp only [t]; nlinarith [Real.sqrt_nonneg (u + m ^ 2)]
      refine ⟨t, ht, ?_⟩
      dsimp only [g, t]
      nlinarith
  let G : ℝ → ℂ := fun u => ((u + m ^ 2 : ℝ) : ℂ) ^ (((-(a + 1) / 2 : ℝ) : ℂ)) *
      ((u + x * y : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)
  have H := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (f := g) (f' := fun t => 2 * (t + m))
    (fun t _ => ((((hasDerivAt_id t).pow 2).add
        ((hasDerivAt_id t).const_mul (2 * m))).hasDerivWithinAt).congr_deriv (by simp; ring))
    hmono.injOn G
  rw [himg] at H
  change (∫ u in Ioi (0 : ℝ), G u) = _
  rw [H, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change 0 < t at ht
  have htx : 0 < t + x := by linarith
  have hty : 0 < t + y := by linarith
  have htm : 0 < t + m := by linarith
  have e1 : g t + m ^ 2 = (t + m) ^ 2 := by dsimp only [g]; ring
  have e2 : g t + x * y = (t + x) * (t + y) := by dsimp only [g, m]; ring
  simp only [G, e1, e2, abs_of_pos (by positivity : 0 < 2 * (t + m)), Complex.real_smul]
  rw [← ofReal_cpow (sq_nonneg _) _, ← ofReal_cpow (mul_nonneg htx.le hty.le) _,
    ← ofReal_cpow htx.le _, ← ofReal_cpow hty.le _, ← ofReal_cpow htm.le _]
  have Hreal : (2 * (t + m)) *
      (((t + m) ^ 2) ^ (-(a + 1) / 2) * ((t + x) * (t + y)) ^ (-1 / 2 : ℝ)) =
      2 * ((t + x) ^ (-1 / 2 : ℝ) * (t + y) ^ (-1 / 2 : ℝ) * (t + m) ^ (-a)) := by
    rw [Real.mul_rpow htx.le hty.le, ← Real.rpow_natCast_mul htm.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-(a + 1) / 2) = -a - 1 by ring]
    have he : (t + m) * (t + m) ^ (-a - 1) = (t + m) ^ (-a) := by
      calc _ = (t + m) ^ (1 + (-a - 1)) := by rw [Real.rpow_add htm, Real.rpow_one]
        _ = _ := by congr 1; ring
    linear_combination (2 * (t + x) ^ (-(1 / 2) : ℝ) * (t + y) ^ (-(1 / 2) : ℝ)) * he
  exact_mod_cast Hreal

/-- The quadratic transformation of a three-node R-function at its middle argument,
for positive real arguments and positive real exponent. -/
lemma symmetricEllipticR_arithmetic_progression_quadratic_ofReal {x y a : ℝ} (hx : 0 < x)
    (hy : 0 < y) (ha : 0 < a) :
    symmetricEllipticR (a : ℂ) ![1 / 2, 1 / 2, (a : ℂ)] ![(x : ℂ), y, ((x + y) / 2 : ℝ)] =
      symmetricEllipticR ((a / 2 : ℝ) : ℂ) ![(((a + 1) / 2 : ℝ) : ℂ), 1 / 2]
        ![((((x + y) / 2) ^ 2 : ℝ) : ℂ), ((x * y : ℝ) : ℂ)] := by
  let m := (x + y) / 2
  have hm : 0 < m := by dsimp only [m]; positivity
  have hleft := symmetricEllipticR_eq_integral (a := (a : ℂ)) (a' := 1)
    (b := ![1 / 2, 1 / 2, (a : ℂ)])
    (show 0 < (a : ℂ).re from ha) (by norm_num)
    (by simp [Fin.sum_univ_three]; ring) (vec3_mem_carlsonRSlitDomain
      (ofReal_mem_slitPlane.mpr hx) (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hm))
  have hright := symmetricEllipticR_eq_integral (a := ((a / 2 : ℝ) : ℂ)) (a' := 1)
    (b := ![(((a + 1) / 2 : ℝ) : ℂ), 1 / 2])
    (by simp; positivity) (by norm_num)
    (by simp [Fin.sum_univ_two]; ring) (vec2_mem_carlsonRSlitDomain
      (ofReal_mem_slitPlane.mpr (sq_pos_of_pos hm)) (ofReal_mem_slitPlane.mpr (mul_pos hx hy)))
  rw [hleft, hright, Complex.betaIntegral_eval_one_right (show 0 < (a : ℂ).re from ha),
    Complex.betaIntegral_eval_one_right (by simp; positivity)]
  simp only [one_div, inv_inv, sub_self, cpow_zero, one_mul, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
  have H := integral_cpow_arithmetic_progression_quadratic (a := a) hx hy
  change (∫ u in Ioi (0 : ℝ), ((u + m ^ 2 : ℝ) : ℂ) ^ (((-(a + 1) / 2 : ℝ) : ℂ)) *
      ((u + x * y : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)) =
    2 * ∫ t in Ioi (0 : ℝ), ((t + x : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) *
      ((t + y : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) * ((t + m : ℝ) : ℂ) ^ ((-a : ℝ) : ℂ) at H
  push_cast at H ⊢
  norm_num only [neg_div] at H ⊢
  rw [H]
  ring

/-- Composing `R` with an analytic node map is analytic whenever the nodes stay on their
principal slit branches at the base point. -/
lemma analyticAt_symmetricEllipticR_comp {n : ℕ} (a : ℂ) (b : Fin n → ℂ)
    {f : ℂ → Fin n → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w)
    (hw : f w ∈ Carlson.carlsonRSlitDomain) :
    AnalyticAt ℂ (fun v => symmetricEllipticR a b (f v)) w := by
  have H : AnalyticAt ℂ (fun v => Carlson.carlsonR (-a) b (f v)) w := by
    unfold Carlson.carlsonR
    exact analyticAt_const.mul (Carlson.analyticAt_regCarlsonR_comp
      analyticAt_const analyticAt_const hf hw)
  apply H.congr
  filter_upwards [hf.continuousAt.eventually
      (Carlson.isOpen_carlsonRSlitDomain.mem_nhds hw)] with v hv
  exact (symmetricEllipticR_of_mem a b hv).symm

/-- The arithmetic-progression quadratic transformation continues to all pairs of nodes
in the open right half-plane. -/
lemma symmetricEllipticR_arithmetic_progression_quadratic {a : ℝ} (ha : 0 < a) {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) :
    symmetricEllipticR (a : ℂ) ![1 / 2, 1 / 2, (a : ℂ)] ![x, y, (x + y) / 2] =
      symmetricEllipticR ((a / 2 : ℝ) : ℂ) ![(((a + 1) / 2 : ℝ) : ℂ), 1 / 2]
        ![((x + y) / 2) ^ 2, x * y] := by
  have hm (X Y : ℂ) (hX : 0 < X.re) (hY : 0 < Y.re) : 0 < ((X + Y) / 2).re := by
    simp only [div_ofNat_re, add_re]; linarith
  apply Carlson.TwoVariable.eqOn_rightHalfPlane₂_of_real
    (F := fun X Y => symmetricEllipticR (a : ℂ) ![1 / 2, 1 / 2, (a : ℂ)] ![X, Y, (X + Y) / 2])
    (G := fun X Y => symmetricEllipticR ((a / 2 : ℝ) : ℂ) ![(((a + 1) / 2 : ℝ) : ℂ), 1 / 2]
      ![((X + Y) / 2) ^ 2, X * Y]) ?_ ?_ ?_ ?_ ?_ hx hy
  · intro Y hY X hX
    apply analyticAt_symmetricEllipticR_comp
    · apply analyticAt_pi_iff.mpr
      intro i; fin_cases i <;> dsimp <;> fun_prop
    · exact vec3_mem_carlsonRSlitDomain (Or.inl hX) (Or.inl hY) (Or.inl (hm X Y hX hY))
  · intro Y hY X hX
    apply analyticAt_symmetricEllipticR_comp
    · apply analyticAt_pi_iff.mpr
      intro i; fin_cases i <;> dsimp <;> fun_prop
    · exact vec2_mem_carlsonRSlitDomain
        (by simpa only [pow_two] using
          Carlson.mul_mem_slitPlane_of_re_pos (hm X Y hX hY) (hm X Y hX hY))
        (Carlson.mul_mem_slitPlane_of_re_pos hX hY)
  · intro X hX Y hY
    apply analyticAt_symmetricEllipticR_comp
    · apply analyticAt_pi_iff.mpr
      intro i; fin_cases i <;> dsimp <;> fun_prop
    · exact vec3_mem_carlsonRSlitDomain (Or.inl hX) (Or.inl hY) (Or.inl (hm X Y hX hY))
  · intro X hX Y hY
    apply analyticAt_symmetricEllipticR_comp
    · apply analyticAt_pi_iff.mpr
      intro i; fin_cases i <;> dsimp <;> fun_prop
    · exact vec2_mem_carlsonRSlitDomain
        (by simpa only [pow_two] using
          Carlson.mul_mem_slitPlane_of_re_pos (hm X Y hX hY) (hm X Y hX hY))
        (Carlson.mul_mem_slitPlane_of_re_pos hX hY)
  · intro X Y hY hYX
    have H := symmetricEllipticR_arithmetic_progression_quadratic_ofReal (hY.trans hYX) hY ha
    simpa only [ofReal_pow, ofReal_div, ofReal_add, ofReal_ofNat, ofReal_mul] using H

/-! ### §19.20(i) `R_F` -/

/-- DLMF 19.20.1 (first): `R_F(x, x, x) = x^{-1/2}`, `x ∈ ℂ \ (-∞, 0]`. -/
@[dlmf 19.20.E1]
theorem symmetricEllipticRF_self {x : ℂ} (hx : x ∈ slitPlane) : symmetricEllipticRF x x x =
    x ^ (-1 / 2 : ℂ) := by
  rw [symmetricEllipticRF_eq_carlsonRF hx hx hx, Carlson.carlsonRF_self hx]

/-- DLMF 19.20.1 (second): `R_F(λx, λy, λz) = λ^{-1/2} R_F(x, y, z)`, `λ > 0`. -/
@[dlmf 19.20.E1]
theorem symmetricEllipticRF_smul {l : ℝ} (hl : 0 < l) {x y z : ℂ} (hx : x ∈ slitPlane)
    (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) :
    symmetricEllipticRF (l * x) (l * y) (l * z) = (l : ℂ) ^ (-1 / 2 : ℂ) *
        symmetricEllipticRF x y z := by
  rw [symmetricEllipticRF_eq_symmetricEllipticR (TauCeti.ofReal_mul_mem_slitPlane hl hx)
      (TauCeti.ofReal_mul_mem_slitPlane hl hy)
    (TauCeti.ofReal_mul_mem_slitPlane hl hz), symmetricEllipticRF_eq_symmetricEllipticR hx hy hz]
  have : (![(l : ℂ) * x, l * y, l * z] : Fin 3 → ℂ) = fun i => (l : ℂ) * ![x, y, z] i := by
    funext i; fin_cases i <;> rfl
  rw [this, symmetricEllipticR_ofReal_mul _ _ hl (vec3_mem_carlsonRSlitDomain hx hy hz)]
  congr 2; ring

/-- DLMF 19.20.1 (third): `R_F(x, y, y) = R_C(x, y)` (for every `x` and `y` not a negative real;
see `symmetricEllipticRC_eq_symmetricEllipticRF`). -/
@[dlmf 19.20.E1]
theorem symmetricEllipticRF_self_right (x : ℂ) {y : ℂ} (hy : ¬ IsNegReal y) :
    symmetricEllipticRF x y y = symmetricEllipticRC x y :=
  (symmetricEllipticRC_eq_symmetricEllipticRF x hy).symm

/-- DLMF 19.20.1 (fourth): `R_F(0, y, y) = (π/2) y^{-1/2}`, `y ∈ ℂ \ (-∞, 0]`. -/
@[dlmf 19.20.E1]
theorem symmetricEllipticRF_zero_self {y : ℂ} (hy : y ∈ slitPlane) :
    symmetricEllipticRF 0 y y = (π / 2) * y ^ (-1 / 2 : ℂ) := by
  rw [symmetricEllipticRF_zero_left hy hy]
  have : (![y, y] : Fin 2 → ℂ) = fun _ => y := by funext i; fin_cases i <;> rfl
  rw [this, symmetricEllipticR_const _ _ hy (Complex.Gamma_ne_zero_of_re_pos (by simp))]
  congr 2; ring

/-- DLMF 19.20.1 (fifth): `R_F(0, 0, z) = ∞`: the defining integrand is not integrable. -/
@[dlmf 19.20.E1]
theorem not_integrableOn_symmetricEllipticRF_zero_zero {z : ℂ} (hz : z ∈ slitPlane) :
    ¬ IntegrableOn (fun t => (carlsonRootProduct 0 0 z t)⁻¹) (Ioi 0) :=
  not_integrableOn_symmetricEllipticRF_integrand_zero_zero hz

/-- DLMF 19.20.2: the first lemniscate constant
`∫₀¹ dt/√(1 - t⁴) = R_F(0, 1, 2) = Γ(1/4)² / (4 (2π)^{1/2})` (decimal value excluded: numerical). -/
@[dlmf 19.20.E2]
theorem lemniscate_first_symmetricEllipticRF :
    ((∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4) : ℝ) : ℂ) = symmetricEllipticRF 0 1 2 ∧
      symmetricEllipticRF 0 1 2 = ((Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt (2 * π)) : ℝ) : ℂ) := by
  rw [symmetricEllipticRF_zero_one_two, DLMF.EllipticIntegrals.integral_recip_sqrt_one_sub_pow_four]
  exact ⟨rfl, rfl⟩

/-- DLMF 19.20.3 (general lemniscatic case), **domain-restricted** to real `x, y > 0`:
`R_F(x, a, y) = R_{-1/4}(3/4, 1/2; a², xy)`, `a = (x + y)/2`. -/
@[dlmf 19.20.E3 "domain-restricted: real positive x, y; see the complex form for Re x, Re y > 0"]
theorem symmetricEllipticRF_lemniscatic {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    symmetricEllipticRF x ((x + y) / 2 : ℝ) y =
      symmetricEllipticR (1 / 4) ![3 / 4, 1 / 2]
          ![((((x + y) / 2) ^ 2 : ℝ) : ℂ), ((x * y : ℝ) : ℂ)] := by
  have hm : 0 < (x + y) / 2 := by positivity
  rw [symmetricEllipticRF_comm_right,
      symmetricEllipticRF_eq_symmetricEllipticR (ofReal_mem_slitPlane.mpr hx)
    (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hm)]
  have H := symmetricEllipticR_arithmetic_progression_quadratic_ofReal (a := 1 / 2) hx
      hy (by norm_num)
  norm_num at H
  have hb : (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℂ) = fun _ => 1 / 2 := by
    funext i; fin_cases i <;> rfl
  rw [hb] at H
  convert H using 1 <;> norm_num

/-- DLMF 19.20.3, corrected complex form: `R_F(x, a, y) = R_{-1 / 4}(3 / 4, 1/2; a², xy)`,
`a = (x + y)/2`, for complex `x, y` with `ℜ x > 0` and `ℜ y > 0`. **Corrected from the printed DLMF
formula**: DLMF states it under the 19.16(i) constraints only, but it fails there, e.g. at
`x = -1 + i`, `y = -1 + 2i` the two sides differ by a factor `±i`. -/
@[dlmf 19.20.E3 "corrected: complex x, y with Re x, Re y > 0"]
theorem symmetricEllipticRF_lemniscatic_complex {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    symmetricEllipticRF x ((x + y) / 2) y =
      symmetricEllipticR (1 / 4) ![3 / 4, 1 / 2] ![((x + y) / 2) ^ 2, x * y] := by
  have hm : 0 < ((x + y) / 2).re := by simp only [div_ofNat_re, add_re]; linarith
  rw [symmetricEllipticRF_comm_right,
      symmetricEllipticRF_eq_symmetricEllipticR (Or.inl hx) (Or.inl hy) (Or.inl hm)]
  have H := symmetricEllipticR_arithmetic_progression_quadratic (a := 1 / 2) (by norm_num) hx hy
  norm_num at H
  have hb : (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℂ) = fun _ => 1 / 2 := by
    funext i; fin_cases i <;> rfl
  rw [hb] at H
  exact H

/-! ### §19.20(ii) `R_G` -/

/-- DLMF 19.20.4 (first): `R_G(x, x, x) = x^{1/2}`. -/
@[dlmf 19.20.E4]
theorem symmetricEllipticRG_self {x : ℂ} (hx : x ∈ slitPlane) : symmetricEllipticRG x x x =
    x ^ (1 / 2 : ℂ) := by
  rw [symmetricEllipticRG_eq_symmetricEllipticR hx hx hx]
  have : (![x, x, x] : Fin 3 → ℂ) = fun _ => x := by funext i; fin_cases i <;> rfl
  rw [this, symmetricEllipticR_const _ _ hx (Complex.Gamma_ne_zero_of_re_pos (by simp))]
  congr 1; ring

/-- DLMF 19.20.4 (second): `R_G(λx, λy, λz) = λ^{1/2} R_G(x, y, z)`, `λ > 0`. -/
@[dlmf 19.20.E4]
theorem symmetricEllipticRG_smul {l : ℝ} (hl : 0 < l) {x y z : ℂ} (hx : x ∈ slitPlane)
    (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) :
    symmetricEllipticRG (l * x) (l * y) (l * z) = (l : ℂ) ^ (1 / 2 : ℂ) *
        symmetricEllipticRG x y z := by
  rw [symmetricEllipticRG_eq_symmetricEllipticR (TauCeti.ofReal_mul_mem_slitPlane hl hx)
      (TauCeti.ofReal_mul_mem_slitPlane hl hy)
    (TauCeti.ofReal_mul_mem_slitPlane hl hz), symmetricEllipticRG_eq_symmetricEllipticR hx hy hz]
  have : (![(l : ℂ) * x, l * y, l * z] : Fin 3 → ℂ) = fun i => (l : ℂ) * ![x, y, z] i := by
    funext i; fin_cases i <;> rfl
  rw [this, symmetricEllipticR_ofReal_mul _ _ hl (vec3_mem_carlsonRSlitDomain hx hy hz)]
  congr 2; ring

/-- `∫₀^∞ dt / ((t + z)^{1/2} (t + z)) = 2 z^{-1/2}` for `z ∈ ℂ \ (-∞, 0]`. -/
private lemma integral_Ioi_inv_cpow_half_mul {z : ℂ} (hz : z ∈ slitPlane) :
    ∫ t in Ioi (0 : ℝ), (((t : ℂ) + z) ^ (1 / 2 : ℂ) * ((t : ℂ) + z))⁻¹ =
      2 * (z ^ (1 / 2 : ℂ))⁻¹ := by
  obtain ⟨c1, hc1, h1⟩ := exists_mul_sqrt_add_one_le_norm_cpow_half hz
  obtain ⟨c2, hc2, h2⟩ := exists_mul_add_one_le_norm_ofReal_add hz
  have hz' : ∀ t : ℝ, 0 ≤ t → (t : ℂ) + z ∈ slitPlane := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · simpa using hz
    · exact ofReal_pos_add_mem_slitPlane ht (Or.inl hz)
  have hint : IntegrableOn (fun t : ℝ => (((t : ℂ) + z) ^ (1 / 2 : ℂ) * ((t : ℂ) + z))⁻¹)
      (Ioi 0) := by
    refine integrableOn_Ioi_of_norm_le_inv_sqrt_mul (C := (c1 * c2)⁻¹) ?_ fun t ht => ?_
    · refine ((continuousOn_ofReal_add_cpow_half (Or.inl hz)).mul
        (continuous_ofReal.add continuous_const).continuousOn).inv₀ fun t ht => ?_
      exact mul_ne_zero (ofReal_pos_add_cpow_half_ne_zero ht (Or.inl hz))
        (slitPlane_ne_zero (ofReal_pos_add_mem_slitPlane ht (Or.inl hz)))
    · have a1 := h1 t ht.le
      have a2 := h2 t ht.le
      have hs : Real.sqrt t ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by linarith)
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      rw [norm_inv, norm_mul, ← mul_inv]
      have hp : 0 < ‖((t : ℂ) + z) ^ (1 / 2 : ℂ)‖ * ‖(t : ℂ) + z‖ :=
        mul_pos (lt_of_lt_of_le (by positivity) a1) (lt_of_lt_of_le (by positivity) a2)
      rw [inv_le_inv₀ hp (by positivity)]
      calc c1 * c2 * (Real.sqrt t * (t + 1)) = (c1 * Real.sqrt t) * (c2 * (t + 1)) := by ring
        _ ≤ (c1 * Real.sqrt (t + 1)) * (c2 * (t + 1)) := by gcongr
        _ ≤ _ := mul_le_mul a1 a2 (by positivity) (norm_nonneg _)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => -2 * (((s : ℂ) + z) ^ (1 / 2 : ℂ))⁻¹)
      ((((t : ℂ) + z) ^ (1 / 2 : ℂ) * ((t : ℂ) + z))⁻¹) t := by
    intro t ht
    have h := ((hasDerivAt_ofReal_add_cpow_half (hz' t (le_of_lt ht))).inv
      (ofReal_pos_add_cpow_half_ne_zero ht (Or.inl hz))).const_mul (-2 : ℂ)
    convert h using 1
    have hu0 := ofReal_pos_add_cpow_half_ne_zero ht (Or.inl hz)
    have hw0 := slitPlane_ne_zero (ofReal_pos_add_mem_slitPlane ht (Or.inl hz))
    field_simp
  have hcont : ContinuousWithinAt (fun s : ℝ => -2 * (((s : ℂ) + z) ^ (1 / 2 : ℂ))⁻¹) (Ici 0) 0 :=
    (continuousAt_const.mul ((continuousAt_ofReal_add_cpow_half (hz' 0 le_rfl)).inv₀
      (cpow_half_ne_zero_of_mem_slitPlane (hz' 0 le_rfl)))).continuousWithinAt
  have hlim : Tendsto (fun s : ℝ => -2 * (((s : ℂ) + z) ^ (1 / 2 : ℂ))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => 2 * (c1 * Real.sqrt (t + 1))⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have a1 := h1 t ht.le
      rw [norm_mul, norm_inv, norm_neg, Complex.norm_ofNat]
      gcongr
    · have : Tendsto (fun t : ℝ => Real.sqrt (t + 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
      simpa using ((this.const_mul_atTop hc1).inv_tendsto_atTop).const_mul 2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  simp

/-- DLMF 19.20.4 (third and fourth): `R_G(0, y, y) = (π/4) y^{1/2}` and
`R_G(0, 0, z) = (1/2) z^{1/2}`, `y, z ∈ ℂ \ (-∞, 0]`. -/
@[dlmf 19.20.E4]
theorem symmetricEllipticRG_zero_self {y z : ℂ} (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) :
    symmetricEllipticRG 0 y y = (π / 4) * y ^ (1 / 2 : ℂ) ∧
      symmetricEllipticRG 0 0 z = (1 / 2) * z ^ (1 / 2 : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [(symmetricEllipticRG_zero_left hy hy).1]
    have : (![y, y] : Fin 2 → ℂ) = fun _ => y := by funext i; fin_cases i <;> rfl
    rw [this, symmetricEllipticR_const _ _ hy (Complex.Gamma_ne_zero_of_re_pos (by simp))]
    congr 2; ring
  · have hI := integral_Ioi_inv_cpow_half_mul hz
    have e : ∀ t ∈ Ioi (0 : ℝ), (carlsonRootProduct 0 0 z t)⁻¹ *
        (0 / ((t : ℂ) + 0) + 0 / ((t : ℂ) + 0) + z / ((t : ℂ) + z)) * t =
        z * (((t : ℂ) + z) ^ (1 / 2 : ℂ) * ((t : ℂ) + z))⁻¹ := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
      simp only [carlsonRootProduct, add_zero, zero_div, zero_add]
      rw [cpow_half_mul_cpow_half]
      have hu0 := ofReal_pos_add_cpow_half_ne_zero ht (Or.inl hz)
      have hw0 := slitPlane_ne_zero (ofReal_pos_add_mem_slitPlane ht (Or.inl hz))
      field_simp
    rw [symmetricEllipticRG, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, hI]
    have hz0 := cpow_half_ne_zero_of_mem_slitPlane hz
    have hsq := cpow_half_mul_cpow_half z
    field_simp
    linear_combination (-4 : ℂ) * hsq

/-- DLMF 19.20.5: `2 R_G(x, y, y) = y R_C(x, y) + √x`, `x` admissible, `y ∈ ℂ \ (-∞, 0]`. -/
@[dlmf 19.20.E5]
theorem two_mul_symmetricEllipticRG_self_right {x y : ℂ} (hx : IsCarlsonArgument x)
    (hy : y ∈ slitPlane) :
    2 * symmetricEllipticRG x y y = y * symmetricEllipticRC x y + x ^ (1 / 2 : ℂ) := by
  rw [two_mul_symmetricEllipticRG hx hy hy, symmetricEllipticRC_eq_symmetricEllipticRF x
    (not_isNegReal_of_mem_slitPlane hy)]
  have hy0 : y ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero_of_mem_slitPlane hy
  rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg]
  field_simp
  ring

/-! ### §19.20(iii) `R_J` -/

/-- DLMF 19.20.6 (first): `R_J(x, x, x, x) = x^{-3/2}`. -/
@[dlmf 19.20.E6]
theorem symmetricEllipticRJ_self {x : ℂ} (hx : x ∈ slitPlane) :
    symmetricEllipticRJ x x x x = x ^ (-3 / 2 : ℂ) := by
  rw [symmetricEllipticRJ_eq_symmetricEllipticR hx hx hx hx]
  have : (![x, x, x, x] : Fin 4 → ℂ) = fun _ => x := by funext i; fin_cases i <;> rfl
  have hG : Gamma (∑ i, (![1 / 2, 1 / 2, 1 / 2, 1] : Fin 4 → ℂ) i) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [Fin.sum_univ_four]; norm_num)
  rw [this, symmetricEllipticR_const _ _ hx hG]
  congr 1; ring

/-- DLMF 19.20.6 (second): `R_J(λx, λy, λz, λp) = λ^{-3/2} R_J(x, y, z, p)`, `λ > 0`
(slit-plane variables). -/
@[dlmf 19.20.E6]
theorem symmetricEllipticRJ_smul {l : ℝ} (hl : 0 < l) {x y z p : ℂ} (hx : x ∈ slitPlane)
    (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) (hp : p ∈ slitPlane) :
    symmetricEllipticRJ (l * x) (l * y) (l * z) (l * p) = (l : ℂ) ^ (-3 / 2 : ℂ) *
        symmetricEllipticRJ x y z p := by
  rw [symmetricEllipticRJ_eq_symmetricEllipticR (TauCeti.ofReal_mul_mem_slitPlane hl hx)
      (TauCeti.ofReal_mul_mem_slitPlane hl hy)
    (TauCeti.ofReal_mul_mem_slitPlane hl hz) (TauCeti.ofReal_mul_mem_slitPlane hl hp),
    symmetricEllipticRJ_eq_symmetricEllipticR hx hy hz hp]
  have : (![(l : ℂ) * x, l * y, l * z, l * p] : Fin 4 → ℂ) =
      fun i => (l : ℂ) * ![x, y, z, p] i := by
    funext i; fin_cases i <;> rfl
  rw [this, symmetricEllipticR_ofReal_mul _ _ hl (vec4_mem_carlsonRSlitDomain hx hy hz hp)]
  congr 2; ring

/-- DLMF 19.20.6 (third) and 19.20.8 (fourth): `R_J(x, y, z, z) = R_D(x, y, z)` (definitional). -/
@[dlmf 19.20.E6, dlmf 19.20.E8]
theorem symmetricEllipticRJ_self_right (x y z : ℂ) : symmetricEllipticRJ x y z z =
    symmetricEllipticRD x y z := rfl

/-- DLMF 19.20.6 (fourth): `R_J(0, 0, z, p) = ∞`: the defining integrand is not integrable. -/
@[dlmf 19.20.E6]
theorem not_integrableOn_symmetricEllipticRJ_zero_zero {z p : ℂ} (hz : z ∈ slitPlane)
    (hp : p ∈ slitPlane) :
    ¬ IntegrableOn (fun t => (carlsonRootProduct 0 0 z t * ((t : ℂ) + p))⁻¹) (Ioi 0) :=
  not_integrableOn_symmetricEllipticRJ_integrand_zero_zero hz hp

/-- DLMF 19.20.6 (fifth, first equality): `R_J(x, x, x, p) = R_D(p, p, x)`, for `x, p` not
negative reals (stronger than DLMF: no further condition; the integrands agree). -/
@[dlmf 19.20.E6]
theorem symmetricEllipticRJ_self_self_self (p : ℂ) {x : ℂ} (hx : ¬ IsNegReal x)
    (hp : ¬ IsNegReal p) :
    symmetricEllipticRJ x x x p = symmetricEllipticRD p p x := by
  simp only [symmetricEllipticRD, symmetricEllipticRJ, hx, hp, ↓reduceIte, carlsonRootProduct]
  congr 2; funext t
  rw [mul_assoc (((t : ℂ) + x) ^ (1 / 2 : ℂ)), cpow_half_mul_cpow_half,
    cpow_half_mul_cpow_half ((t : ℂ) + p)]
  ring

/-- DLMF 19.20.6 (fifth, second equality): `R_J(x, x, x, p) = 3/(x - p) (R_C(x, p) - 1/√x)`,
`x ≠ p`, `xp ≠ 0`; `x ∈ ℂ \ (-∞, 0]`, `p ∈ ℂ \ (-∞, 0]` (principal-value case: see 19.20.8). -/
@[dlmf 19.20.E6]
theorem symmetricEllipticRJ_self_self_self_eq {x p : ℂ} (hx : x ∈ slitPlane) (hp : p ∈ slitPlane)
    (hxp : x ≠ p) :
    symmetricEllipticRJ x x x p = 3 / (x - p) *
        (symmetricEllipticRC x p - 1 / x ^ (1 / 2 : ℂ)) := by
  rw [symmetricEllipticRJ_self_self_self p (not_isNegReal_of_mem_slitPlane hx)
    (not_isNegReal_of_mem_slitPlane hp)]
  exact symmetricEllipticRD_self_left_eq_sub_symmetricEllipticRC hp hx (Ne.symm hxp)

/-- DLMF 19.20.8 (first): `R_J(0, y, y, p) = 3π / (2(y√p + p√y))`, `p > 0`, `y ∈ ℂ \ (-∞, 0]`. -/
@[dlmf 19.20.E8]
theorem symmetricEllipticRJ_zero_self_self {y : ℂ} (hy : y ∈ slitPlane) {p : ℝ} (hp : 0 < p) :
    symmetricEllipticRJ 0 y y p = 3 * π /
        (2 * (y * (p : ℂ) ^ (1 / 2 : ℂ) + p * y ^ (1 / 2 : ℂ))) := by
  have hp' : (p : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hp
  have e : ∀ w : ℂ, w ^ (-1 / 2 : ℂ) = (w ^ (1 / 2 : ℂ))⁻¹ := fun w => by
    rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg]
  have hRC : ∀ w : ℂ, w ∈ slitPlane → symmetricEllipticRC 0 w = (π / 2) * (w ^ (1 / 2 : ℂ))⁻¹ :=
    fun w hw => by
      rw [← symmetricEllipticRF_self_right 0 (not_isNegReal_of_mem_slitPlane hw),
        symmetricEllipticRF_zero_self hw, e]
  have hY0 := cpow_half_ne_zero_of_mem_slitPlane hy
  have hP0 := cpow_half_ne_zero_of_mem_slitPlane hp'
  have hY2 := Carlson.cpow_half_sq y
  have hP2 := Carlson.cpow_half_sq (p : ℂ)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hpy : (p : ℂ) = y
  · have hD : symmetricEllipticRD 0 (p : ℂ) p = (3 * π / 4) * (p : ℂ) ^ (-3 / 2 : ℂ) := by
      rw [symmetricEllipticRD_zero_left hp' hp']
      have : (![(p : ℂ), p] : Fin 2 → ℂ) = fun _ => (p : ℂ) := by funext i; fin_cases i <;> rfl
      rw [this, symmetricEllipticR_const _ _ hp'
          (Complex.Gamma_ne_zero_of_re_pos (by simp; norm_num))]
      congr 2; ring
    rw [← hpy, symmetricEllipticRJ_self_right, hD]
    rw [show (-3 / 2 : ℂ) = -(1 / 2) + (-1) by norm_num, cpow_add _ _ (slitPlane_ne_zero hp'),
      cpow_neg_one, cpow_neg]
    have hp0 : (p : ℂ) ≠ 0 := slitPlane_ne_zero hp'
    field_simp
    ring
  · rw [symmetricEllipticRJ_self_right_eq_sub_symmetricEllipticRC (Or.inr rfl) hy hp' hpy,
        hRC y hy, hRC _ hp']
    generalize y ^ (1 / 2 : ℂ) = Y at *
    generalize (p : ℂ) ^ (1 / 2 : ℂ) = P at *
    generalize (p : ℂ) = q at *
    subst hY2 hP2
    have h1 : P - Y ≠ 0 := fun h => hpy (by rw [sub_eq_zero.mp h])
    have h2 : P + Y ≠ 0 := fun h => hpy (by rw [eq_neg_of_add_eq_zero_left h]; ring)
    have h3 : P ^ 2 - Y ^ 2 ≠ 0 := by
      rw [show P ^ 2 - Y ^ 2 = (P - Y) * (P + Y) by ring]; exact mul_ne_zero h1 h2
    have h4 : Y ^ 2 * P + P ^ 2 * Y ≠ 0 := by
      rw [show Y ^ 2 * P + P ^ 2 * Y = Y * P * (P + Y) by ring]
      exact mul_ne_zero (mul_ne_zero hY0 hP0) h2
    rw [eq_div_iff (mul_ne_zero two_ne_zero h4)]
    field_simp
    rw [show P ^ 2 - Y ^ 2 = (P - Y) * (P + Y) by ring]
    field_simp
    ring

/-- DLMF 19.20.8 (third), principal-value case, by partial fractions in the truncated
integrals. -/
private lemma symmetricEllipticRJ_self_right_of_neg_real {x y p : ℝ} (hx : 0 ≤ x)
    (hy : 0 < y) (hp : p < 0) :
    symmetricEllipticRJ x y y p = 3 / ((p : ℂ) - y) *
        (symmetricEllipticRC x y - symmetricEllipticRC x p) := by
  set A : ℝ → Set ℝ := fun ε => Ioi (0 : ℝ) \ Icc (-p - ε) (-p + ε) with hA
  set F : ℝ → ℂ := fun t => (carlsonRootProduct x y y t)⁻¹ with hF
  set g : ℝ → ℂ := fun t => (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y))⁻¹ with hg
  set h : ℝ → ℂ := fun t => (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + p))⁻¹ with hh
  set f : ℝ → ℂ := fun t => (carlsonRootProduct x y y t * ((t : ℂ) + p))⁻¹ with hf
  have hxa : (x : ℂ) ∈ slitPlane ∨ (x : ℂ) = 0 := by
    rcases hx.eq_or_lt with h0 | h0
    · right; simp [← h0]
    · left; exact ofReal_mem_slitPlane.mpr h0
  have hys : (y : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hy
  have hFi : IntegrableOn F (Ioi 0) := by
    simpa [F, carlsonRootProduct] using integrableOn_symmetricEllipticRF_integrand hxa hys hys
  have hgF : ∀ t ∈ Ioi (0 : ℝ), g t = F t := by
    intro t _
    simp only [g, F, carlsonRootProduct, mul_assoc, cpow_half_mul_cpow_half]
  have hgi : IntegrableOn g (Ioi 0) :=
    hFi.congr_fun (fun t ht => (hgF t ht).symm) measurableSet_Ioi
  have hAm : ∀ ε, MeasurableSet (A ε) := fun ε => measurableSet_Ioi.diff measurableSet_Icc
  have hmemA : ∀ ε, ∀ t ∈ A ε, 0 < t ∧ ε < |t + p| := by
    intro ε t ht
    refine ⟨ht.1, ?_⟩
    by_contra hc
    push Not at hc
    exact ht.2 ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩
  have hpy : (p : ℂ) - y ≠ 0 := by
    rw [← ofReal_sub]; exact ofReal_ne_zero.mpr (by linarith)
  have hfid : ∀ t, 0 < t → t ≠ -p → f t = ((p : ℂ) - y)⁻¹ * (g t - h t) := by
    intro t ht htp
    have h1 : ((t : ℂ) + x) ^ (1 / 2 : ℂ) ≠ 0 := ofReal_pos_add_cpow_half_ne_zero ht hxa
    have h2 : (t : ℂ) + y ≠ 0 := slitPlane_ne_zero (ofReal_pos_add_mem_slitPlane ht (Or.inl hys))
    have h3 : (t : ℂ) + p ≠ 0 := by
      rw [← ofReal_add]; exact ofReal_ne_zero.mpr (fun e => htp (by linarith))
    simp only [f, g, h, carlsonRootProduct, mul_assoc, cpow_half_mul_cpow_half]
    field_simp
    ring
  have hhi : ∀ ε, 0 < ε → IntegrableOn h (A ε) := by
    intro ε hε
    have hmeas : AEStronglyMeasurable h (volume.restrict (A ε)) :=
      (by fun_prop : Measurable h).aestronglyMeasurable
    refine Integrable.mono' ((hgi.mono_set sdiff_subset).norm.mul_const (1 + (y - p) / ε)) hmeas ?_
    refine (ae_restrict_mem (hAm ε)).mono fun t ht => ?_
    obtain ⟨ht0, htp⟩ := hmemA ε t ht
    have h3 : (t : ℂ) + p ≠ 0 := by
      rw [← ofReal_add]; exact ofReal_ne_zero.mpr (fun e => by simp [e] at htp; linarith)
    have hht : h t = g t * (((t : ℂ) + y) / ((t : ℂ) + p)) := by
      have h1 : ((t : ℂ) + x) ^ (1 / 2 : ℂ) ≠ 0 := ofReal_pos_add_cpow_half_ne_zero ht0 hxa
      have h2 : (t : ℂ) + y ≠ 0 :=
        slitPlane_ne_zero (ofReal_pos_add_mem_slitPlane ht0 (Or.inl hys))
      simp only [g, h]; field_simp
    rw [hht, norm_mul]
    gcongr
    rw [← ofReal_add, ← ofReal_add, ← ofReal_div, norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (by linarith : 0 < t + y)]
    have hap : 0 < |t + p| := lt_trans hε htp
    rw [div_le_iff₀ hap]
    have : t + y ≤ |t + p| + (y - p) := by linarith [le_abs_self (t + p)]
    have h2 : (y - p) / ε * |t + p| ≥ (y - p) := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hε]
      nlinarith
    nlinarith
  have hkey : ∀ ε, 0 < ε → ∫ t in A ε, f t =
      ((p : ℂ) - y)⁻¹ * ((∫ t in A ε, g t) - ∫ t in A ε, h t) := by
    intro ε hε
    rw [setIntegral_congr_fun (hAm ε) (fun t ht => hfid t (hmemA ε t ht).1 (fun e => by
      have := (hmemA ε t ht).2; rw [e, neg_add_cancel, abs_zero] at this; linarith)),
      integral_const_mul, integral_sub (hgi.mono_set sdiff_subset) (hhi ε hε)]
  have hlg := tendsto_setIntegral_diff_Icc_nhdsGT hgi (-p)
  have hlh := tendsto_integral_symmetricEllipticRC_truncated hx hp
  have hgv : ∫ t in Ioi (0 : ℝ), g t = 2 * symmetricEllipticRC x y := by
    rw [symmetricEllipticRC_eq_integral
      (fun hn => by have := hn.2; simp at this; linarith : ¬ IsNegReal (y : ℂ))]
    ring
  have hlim : Tendsto (fun ε => ∫ t in A ε, f t) (𝓝[>] 0)
      (𝓝 (((p : ℂ) - y)⁻¹ * (2 * symmetricEllipticRC x y - 2 * symmetricEllipticRC x p))) := by
    rw [← hgv]
    refine ((hlg.sub hlh).const_mul _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hkey ε hε).symm
  have hneg : IsNegReal (p : ℂ) := ⟨by simp, by simpa using hp⟩
  simp only [symmetricEllipticRJ, hneg, ↓reduceIte, principalValueIoi, ofReal_re]
  rw [hlim.limUnder_eq]
  field_simp

/-- DLMF 19.20.8 (second): `R_J(0, y, y, -q) = -3π / (2√y (y + q))`, `q > 0` (Cauchy principal
value), `y > 0`. -/
@[dlmf 19.20.E8]
theorem symmetricEllipticRJ_zero_self_self_neg {y q : ℝ} (hy : 0 < y) (hq : 0 < q) :
    symmetricEllipticRJ 0 y y (-q : ℝ) = -3 * π / (2 * (y : ℂ) ^ (1 / 2 : ℂ) * (y + q)) := by
  have H := symmetricEllipticRJ_self_right_of_neg_real le_rfl hy (by linarith : -q < 0)
  have hys : (y : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hy
  have hRC : symmetricEllipticRC 0 (y : ℂ) = (π / 2) * ((y : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
    rw [← symmetricEllipticRF_self_right 0 (not_isNegReal_of_mem_slitPlane hys),
      symmetricEllipticRF_zero_self hys, show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg]
  have hRC0 : symmetricEllipticRC ((0 : ℝ) : ℂ) ((-q : ℝ) : ℂ) = 0 := by
    rw [(symmetricEllipticRC_of_neg (by linarith : -q < 0) le_rfl).2.2]
    simp
  rw [ofReal_zero] at H hRC0
  rw [H, hRC, hRC0]
  have hY0 := cpow_half_ne_zero_of_mem_slitPlane hys
  have h1 : ((y : ℂ) + q) ≠ 0 := by rw [← ofReal_add]; exact ofReal_ne_zero.mpr (by linarith)
  have h2 : ((-q : ℝ) : ℂ) - y ≠ 0 := by
    rw [← ofReal_sub]; exact ofReal_ne_zero.mpr (by linarith)
  push_cast at h2 ⊢
  field_simp
  ring

/-- DLMF 19.20.8 (third): `R_J(x, y, y, p) = 3/(p - y) (R_C(x, y) - R_C(x, p))`, `p ≠ y`,
for `x` admissible, `y, p ∈ ℂ \ (-∞, 0]`. -/
@[dlmf 19.20.E8]
theorem symmetricEllipticRJ_self_right_eq {x y p : ℂ} (hx : IsCarlsonArgument x)
    (hy : y ∈ slitPlane)
    (hp : p ∈ slitPlane) (hpy : p ≠ y) :
    symmetricEllipticRJ x y y p = 3 / (p - y) *
        (symmetricEllipticRC x y - symmetricEllipticRC x p) :=
  symmetricEllipticRJ_self_right_eq_sub_symmetricEllipticRC hx hy hp hpy

/-- DLMF 19.20.8 (third), principal-value case: real `x ≥ 0`, `y > 0`, `p < 0`. -/
@[dlmf 19.20.E8]
theorem symmetricEllipticRJ_self_right_eq_of_neg {x y p : ℝ} (hx : 0 ≤ x)
    (hy : 0 < y) (hp : p < 0) :
    symmetricEllipticRJ x y y p = 3 / ((p : ℂ) - y) *
        (symmetricEllipticRC x y - symmetricEllipticRC x p) :=
  symmetricEllipticRJ_self_right_of_neg_real hx hy hp

end DLMF.EllipticIntegrals
