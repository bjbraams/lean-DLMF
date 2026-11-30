/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Basic.Modular
public import DLMFMathlib.NumberTheory.ModularForms.KleinJSurjective
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import DLMF.Weierstrass.Basic.Functions
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.NumberTheory.ModularForms.DedekindEta.DedekindSum
import TauCeti.Analysis.Complex.Sqrt
import DLMF.Weierstrass.SpecialLattices.EquianharmonicValues
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.Theta.Identities.Transformations
import DLMF.Theta.Identities.AdditionAndLanden
import DLMF.Theta.Products.LogDerivativesAndDoubleProducts
import DLMF.Theta.Products.InfiniteProducts
import DLMF.Theta.SeriesAndZeros
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import DLMF.JacobiElliptic.Basic.ThetaShifts
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import DLMF.Weierstrass.Basic.LatticesAndSigma
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import DLMF.Weierstrass.ModularFunctionsBasic

/-!
# Elliptic modular functions

The elliptic modular function `λ(τ)`, Klein's complete invariant `J(τ)` and Dedekind's eta
function (DLMF §§23.15–23.19): transformations under `SL(2, ℤ)`, the relations with the lattice
invariants and the special values of `η`. The products, the theta formula for `J` and the
special values of `λ` and `J` live in `DLMF.Weierstrass.ModularFunctionsBasic`. The definitions
of `λ`, `J`, the
bilinear transformations, the notions of §23.15(i), the Dedekind sum and the eta multiplier are
in `DLMF.Weierstrass.Basic.Modular`; `J` is `ModularForm.kleinJ = E₄³/(E₄³ - E₆²)`.

## Main results

* `eta_special`: values of `η` at `i` and `e^{πi/3}` (DLMF 23.17.3).

* `modularLambda_smul`, `modularLambda_smul_of_even`, `isCuspForm_modularLambda`: DLMF
  23.18.1–23.18.3.
* `isModularFunction_kleinJ`: DLMF 23.18.4 (the invariance itself is
  `ModularForm.kleinJ_smul`).
* `eta_smul`, `isModularFunction_eta`: DLMF 23.18.5.
* `modularLambda_eq_eta`, `kleinJ_eq_modularLambda`, `kleinJ_eq_invariants`,
  `latticeDiscriminant_eq_eta`: DLMF 23.19.1–23.19.4.

## Implementation notes

`λ` is defined from the project's theta functions in lattice-parameter form `θⱼ(0|τ)`
(`DLMF.Theta.jacobiThetaTwoNullTau` etc.), and the theta formula 23.15.7 for `J` is proved from
the lattice form 23.19.3 and Mathlib's Eisenstein series; Dedekind's eta function is Mathlib's
`ModularForm.eta`. The transformation law 23.18.5 is derived from TauCeti's
`TauCeti.ModularForm.eta_smul_of_c_pos`. DLMF writes `θⱼ(0, q)` with `q = e^{iπτ}`; the nome
form of `θ₂` and of `θ₁'` carries a branch of `q^{1/4}` which only changes them by a fourth root
of unity, and `λ` (fourth powers) and `J` (eighth powers) are unaffected by it.

The transformation 23.15.3 is the Möbius action of `SL(2, ℤ)` on the upper half-plane
(`A • τ` for `A : SL(2, ℤ)`, `τ : ℍ`); `modularMobius_coe` is the bridge to the explicit formula.

The general notions of §23.15(i) are formalized literally: the level `ℓ` is an integer or half
an odd integer, which we encode by the integer `ℓ₂ = 2ℓ`, with `(cτ + d)^ℓ` the principal
power. "Analytic at `q = 0` as a function of `q`" means that `f(τ) = F(e^{iπτ})` with `F`
analytic at `0`.

Terminology in §23.18: DLMF calls `J` "a modular form of level zero for `SL(2, ℤ)`", but by
23.17.5 `J` has a pole `q⁻²/1728` at `q = 0`, so it is not a modular form in the sense of
§23.15(i); it is a modular function (`isModularFunction_kleinJ`).
-/

public section

open Complex Asymptotics Matrix
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

noncomputable section

namespace DLMF.Weierstrass

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

open DLMF.Elliptic DLMF.Theta DLMF.JacobiElliptic
open ModularForm (kleinJ)

/-! ### §23.18 Modular transformations -/

/-- The anharmonic map attached to a matrix mod 2. -/
@[expose]
noncomputable def anharmonicMap (a b c d : ZMod 2) (l : ℂ) : ℂ :=
  if b = 0 ∧ c = 0 then l
  else if a = 0 ∧ d = 0 then 1 - l
  else if b = 0 then 1 / l
  else if a = 0 then 1 / (1 - l)
  else if c = 0 then -l / (1 - l)
  else 1 - 1 / l

/-- The six elements of `SL(2, ZMod 2)`. -/
private lemma zmod_two_sl2_cases (a b c d : ZMod 2) (h : a * d - b * c = 1) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
    (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
    (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) := by
  revert a b c d; decide

/-- The anharmonic maps compose like the matrices mod 2. -/
private lemma anharmonicMap_mul (a b c d a' b' c' d' : ZMod 2) (h : a * d - b * c = 1)
    (h' : a' * d' - b' * c' = 1) {l : ℂ} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    anharmonicMap (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') l =
      anharmonicMap a b c d (anharmonicMap a' b' c' d' l) := by
  have h1' : 1 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1'' : l - 1 ≠ 0 := sub_ne_zero.mpr h1
  rcases zmod_two_sl2_cases a b c d h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  rcases zmod_two_sl2_cases a' b' c' d' h' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  (simp (config := {decide := true}) only [anharmonicMap, ite_true, ite_false]) <;>
  first | ring1 | (field_simp; done) | (field_simp; ring1) |
    (simp only [sub_sub_cancel]; field_simp; ring1) |
    (rw [show 1 - 1 / (1 - l) = -l / (1 - l) by field_simp; ring]; field_simp; ring1) |
    (rw [show 1 - 1 / (1 - l) = -l / (1 - l) by field_simp; ring]; field_simp)

/-- The anharmonic map of `A ∈ SL(2, ℤ)`, through its reduction mod 2. -/
@[expose]
noncomputable def anharmonicMapSL (A : SL(2, ℤ)) (l : ℂ) : ℂ :=
  anharmonicMap (A 0 0) (A 0 1) (A 1 0) (A 1 1) l

/-- The determinant condition mod 2. -/
private lemma det_cast_zmod_two (A : SL(2, ℤ)) :
    ((A 0 0 : ℤ) : ZMod 2) * (A 1 1 : ℤ) - (A 0 1 : ℤ) * (A 1 0 : ℤ) = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  have := congrArg (fun x : ℤ => (x : ZMod 2)) h
  push_cast at this
  exact this

/-- `ψ_{AB} = ψ_A ∘ ψ_B` away from `0, 1`. -/
private lemma anharmonicMapSL_mul (A B : SL(2, ℤ)) {l : ℂ} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    anharmonicMapSL (A * B) l = anharmonicMapSL A (anharmonicMapSL B l) := by
  have e : ∀ i j, ((A * B) i j : ZMod 2) = (A i 0 : ZMod 2) * (B 0 j) + (A i 1) * (B 1 j) := by
    intro i j
    have : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]; push_cast; rfl
  unfold anharmonicMapSL
  rw [e, e, e, e]
  exact anharmonicMap_mul _ _ _ _ _ _ _ _ (det_cast_zmod_two A) (det_cast_zmod_two B) h0 h1

/-- `ψ_1 = id`. -/
private lemma anharmonicMapSL_one (l : ℂ) : anharmonicMapSL 1 l = l := by
  simp [anharmonicMapSL, anharmonicMap]

/-- `λ(τ) ≠ 0, 1` on `ℍ`. -/
private lemma modularLambda_ne_zero_and_ne_one (τ : ℍ) : modularLambda τ ≠ 0 ∧
    modularLambda τ ≠ 1 := by
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero τ.im_pos
  have hj := jacobiThetaNull_fourth_power τ τ.im_pos
  refine ⟨div_ne_zero (pow_ne_zero _ n2) (pow_ne_zero _ n3), fun h => ?_⟩
  rw [modularLambda, div_eq_one_iff_eq (pow_ne_zero _ n3)] at h
  exact pow_ne_zero 4 n4 (by linear_combination -hj - h)

/-- `λ(τ + 1) = -λ/(1 - λ)`. -/
private lemma modularLambda_T_smul (τ : ℍ) :
    modularLambda (ModularGroup.T • τ : ℍ) = -modularLambda τ / (1 - modularLambda τ) := by
  have hc : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by
    rw [modular_T_smul, coe_vadd]; push_cast; ring
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero τ.im_pos
  have hj := jacobiThetaNull_fourth_power τ τ.im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4 hj
  rw [hc, modularLambda, modularLambda]
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau]
  rw [jacobiThetaTwoTau_add_one, jacobiThetaThreeTau_add_one]
  have he : cexp (π * I / 4) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul]; push_cast
    rw [show (4 : ℂ) * (π * I / 4) = π * I by ring, exp_pi_mul_I]
  have h1 : 1 - jacobiThetaTwoTau 0 τ ^ 4 / jacobiThetaThreeTau 0 τ ^ 4 =
      jacobiThetaFourTau 0 τ ^ 4 / jacobiThetaThreeTau 0 τ ^ 4 := by
    field_simp; linear_combination hj
  rw [h1, mul_pow, he]
  field_simp

/-- `λ(-1/τ) = 1 - λ`. -/
private lemma modularLambda_S_smul (τ : ℍ) :
    modularLambda (ModularGroup.S • τ : ℍ) = 1 - modularLambda τ := by
  have hc : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / τ := by
    rw [modular_S_smul, coe_mk, inv_neg, neg_div, one_div]
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero τ.im_pos
  have hj := jacobiThetaNull_fourth_power τ τ.im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4 hj
  have t3 := jacobiThetaThreeTau_neg_inv τ.im_pos 0
  have t4 := jacobiThetaFourTau_neg_inv τ.im_pos 0
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, Complex.exp_zero, one_mul] at t3 t4
  have hs : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0))
  rw [hc, modularLambda, modularLambda]
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau]
  rw [← t3, ← t4, mul_pow, mul_pow]
  set s := (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
  field_simp
  linear_combination -hj

/-- `λ(Aτ) = ψ_A(λ(τ))` for all `A ∈ SL(2, ℤ)` (induction over the generators `S`, `T`). -/
private lemma modularLambda_smul_eq_anharmonicMapSL (A : SL(2, ℤ)) (τ : ℍ) :
    modularLambda (A • τ : ℍ) = anharmonicMapSL A (modularLambda τ) := by
  have hA : A ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  revert τ
  induction hA using Subgroup.closure_induction with
  | mem x hx =>
    intro τ
    rcases hx with rfl | rfl
    · rw [modularLambda_S_smul]
      simp (config := {decide := true}) [anharmonicMapSL, anharmonicMap]
    · rw [modularLambda_T_smul]
      simp (config := {decide := true}) [anharmonicMapSL, anharmonicMap]
  | one => intro τ; rw [one_smul, anharmonicMapSL_one]
  | mul x y _ _ hx hy =>
    intro τ
    obtain ⟨h0, h1⟩ := modularLambda_ne_zero_and_ne_one τ
    rw [mul_smul, hx, hy, anharmonicMapSL_mul x y h0 h1]
  | inv x _ hx =>
    intro τ
    obtain ⟨h0, h1⟩ := modularLambda_ne_zero_and_ne_one (x⁻¹ • τ)
    have := hx (x⁻¹ • τ)
    rw [smul_inv_smul] at this
    rw [this, ← anharmonicMapSL_mul _ _ h0 h1, inv_mul_cancel, anharmonicMapSL_one]

/-- DLMF 23.18.1–23.18.2: `λ(𝒜τ)` equals `λ`, `1 - λ`, `1/λ`, `1/(1 - λ)`, `λ/(λ - 1)`,
`1 - 1/λ` according as `[a b; c d]` has parities `[o e; e o]`, `[e o; o e]`, `[o e; o o]`,
`[e o; o o]`, `[o o; e o]`, `[o o; o e]` (`e` even, `o` odd), for `ℑτ > 0`. -/
@[dlmf 23.18.E1, dlmf 23.18.E2]
theorem modularLambda_smul (A : SL(2, ℤ)) (τ : ℍ) :
    let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
    let l := modularLambda τ; let l' := modularLambda (A • τ : ℍ)
    (Odd a → Even b → Even c → Odd d → l' = l) ∧
    (Even a → Odd b → Odd c → Even d → l' = 1 - l) ∧
    (Odd a → Even b → Odd c → Odd d → l' = 1 / l) ∧
    (Even a → Odd b → Odd c → Odd d → l' = 1 / (1 - l)) ∧
    (Odd a → Odd b → Even c → Odd d → l' = l / (l - 1)) ∧
    (Odd a → Odd b → Odd c → Even d → l' = 1 - 1 / l) := by
  intro a b c d l l'
  have key : l' = anharmonicMap (a : ZMod 2) b c d l := modularLambda_smul_eq_anharmonicMapSL A τ
  have hl1 : l - 1 = -(1 - l) := by ring
  simp only [← ZMod.intCast_eq_one_iff_odd, ← ZMod.intCast_eq_zero_iff_even]
  refine ⟨fun ha hb hc hd => ?_, fun ha hb hc hd => ?_, fun ha hb hc hd => ?_,
    fun ha hb hc hd => ?_, fun ha hb hc hd => ?_, fun ha hb hc hd => ?_⟩ <;>
  rw [key, ha, hb, hc, hd] <;> simp (config := {decide := true}) [anharmonicMap];
  rw [hl1, div_neg, neg_div]

/-- DLMF 23.18.3: if `a - 1, b, c, d - 1` are all even then `λ(𝒜τ) = λ(τ)`. -/
@[dlmf 23.18.E3]
theorem modularLambda_smul_of_even (A : SL(2, ℤ)) (τ : ℍ) (ha : Even (A 0 0 - 1))
    (hb : Even (A 0 1)) (hc : Even (A 1 0)) (hd : Even (A 1 1 - 1)) :
    modularLambda (A • τ : ℍ) = modularLambda τ := by
  have hao : Odd (A 0 0) := by
    obtain ⟨r, hr⟩ := ha; exact ⟨r, by omega⟩
  have hdo : Odd (A 1 1) := by
    obtain ⟨r, hr⟩ := hd; exact ⟨r, by omega⟩
  exact (modularLambda_smul A τ).1 hao hb hc hdo

open Topology in
/-- §23.18 after 23.18.3: `λ` is a cusp form of level zero for the subgroup of 23.18.3, which is
the principal congruence subgroup `Γ(2)`. -/
@[dlmf 23.18.E3]
theorem isCuspForm_modularLambda : IsCuspForm (CongruenceSubgroup.Gamma 2) 0 modularLambda := by
  have hdiff : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ modularLambda τ := fun τ hτ => by
    obtain ⟨-, n3, -⟩ := jacobiThetaNullTau_ne_zero hτ
    exact ((differentiableAt_jacobiThetaTwoTau_zero hτ).pow 4).div
        ((differentiableAt_jacobiThetaThreeTau_zero hτ).pow 4)
      (pow_ne_zero 4 n3)
  have hper : Function.Periodic modularLambda 2 := fun τ => by
    simp only [modularLambda, jacobiThetaTwoNullTau, jacobiThetaThreeNullTau]
    rw [show τ + 2 = τ + 1 + 1 by ring, jacobiThetaTwoTau_add_one, jacobiThetaTwoTau_add_one,
      jacobiThetaThreeTau_add_one, jacobiThetaFourTau_add_one, mul_pow, mul_pow, ← mul_assoc,
      ← mul_pow, ← Complex.exp_add,
      show π * I / 4 + π * I / 4 = π * I / 2 by ring, ← Complex.exp_nat_mul]
    rw [show ((4 : ℕ) : ℂ) * (π * I / 2) = 2 * π * I by push_cast; ring, Complex.exp_two_pi_mul_I,
      one_mul]
  set Iinf : Filter ℂ := Filter.comap Complex.im Filter.atTop with hI
  have hev : ∀ᶠ τ in Iinf, 0 < τ.im := by
    rw [hI]; exact Filter.preimage_mem_comap (Filter.Ioi_mem_atTop 0)
  have hθ3 : Filter.Tendsto (fun τ => jacobiThetaThreeTau 0 τ) Iinf (𝓝 1) := by
    have h1 := isBigO_at_im_infty_jacobiTheta_sub_one
    have h2 : Filter.Tendsto (fun τ : ℂ => Real.exp (-π * τ.im)) Iinf (𝓝 0) := by
      have : Filter.Tendsto (fun τ : ℂ => π * τ.im) Iinf Filter.atTop :=
        Filter.tendsto_comap.const_mul_atTop Real.pi_pos
      refine (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp this)).congr
        fun τ => ?_
      simp [neg_mul]
    have h3 := (h1.trans_tendsto h2)
    have h4 := h3.add_const 1
    simp only [sub_add_cancel, zero_add] at h4
    refine h4.congr fun τ => ?_
    simp [jacobiThetaThreeTau, jacobiTheta_eq_jacobiTheta₂]
  have hθ4 : Filter.Tendsto (fun τ => jacobiThetaFourTau 0 τ) Iinf (𝓝 1) := by
    have hs : Filter.Tendsto (fun τ : ℂ => τ + 1) Iinf Iinf := by
      rw [hI, Filter.tendsto_comap_iff]
      simpa [Function.comp_def] using Filter.tendsto_comap
    refine (hθ3.comp hs).congr fun τ => ?_
    simp [jacobiThetaThreeTau_add_one]
  have hzero : Filter.Tendsto modularLambda Iinf (𝓝 0) := by
    have := ((hθ3.pow 4).sub (hθ4.pow 4)).div (hθ3.pow 4) (by norm_num)
    simp only [one_pow, sub_self, zero_div] at this
    refine this.congr' ?_
    filter_upwards [hev] with τ hτ
    have hj := jacobiThetaNull_fourth_power τ hτ
    simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at hj
    simp only [Pi.div_apply, modularLambda, jacobiThetaTwoNullTau, jacobiThetaThreeNullTau]
    rw [hj]; ring
  have hhol : ∀ᶠ τ in Iinf, DifferentiableAt ℂ modularLambda τ := hev.mono hdiff
  have hbd : Filter.BoundedAtFilter Iinf modularLambda :=
    Filter.ZeroAtFilter.boundedAtFilter hzero
  set F := Function.Periodic.cuspFunction 2 modularLambda
  have hF0 : DifferentiableAt ℂ F 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero (by norm_num) hper hhol hbd
  have hFn : ∀ᶠ q in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F q :=
    Function.Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero (by norm_num) hper
      hhol
  have hFa : AnalyticAt ℂ F 0 := by
    refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
    have := hFn
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with q hq
    by_cases h0 : q = 0
    · rw [h0]; exact hF0
    · exact hq h0
  refine ⟨⟨?_, fun A hA => ⟨1, fun τ => ?_⟩⟩, F, hFa,
    Function.Periodic.cuspFunction_zero_of_zero_at_inf (by norm_num) hzero, fun τ => ?_⟩
  · have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalfPlaneSet
    exact (DifferentiableOn.analyticOnNhd (fun z hz => (hdiff z hz).differentiableWithinAt)
      hU).meromorphicOn
  · simp only [Int.cast_zero, zero_div, cpow_zero, one_mul]
    rw [CongruenceSubgroup.Gamma_mem] at hA
    obtain ⟨h1, h2, h3, h4⟩ := hA
    rw [modularLambda_smul_eq_anharmonicMapSL, anharmonicMapSL, h1, h2, h3, h4]
    simp [anharmonicMap]
  · rw [← Function.Periodic.eq_cuspFunction (by norm_num) hper τ]
    congr 1
    simp only [Function.Periodic.qParam]
    congr 1
    push_cast
    ring

/-- DLMF 23.18.5: for `𝒜 ∈ SL(2, ℤ)` with `c > 0` and `ℑτ > 0`,
`η(𝒜τ) = ε(𝒜)(-i(cτ + d))^{1/2} η(τ)` with the principal square root. Derived from TauCeti's
Dedekind functional equation `TauCeti.ModularForm.eta_smul_of_c_pos`, using
`√(-i w) = e^{-πi/4} √w` for `ℑw > 0` and `s(-d, c) = -s(d, c)`. -/
@[dlmf 23.18.E5]
theorem eta_smul (A : SL(2, ℤ)) (hc : 0 < A 1 0) (τ : ℍ) :
    η (A • τ : ℍ) = etaMultiplier A * (-I * ((A 1 0 : ℂ) * τ + A 1 1)) ^ (1 / 2 : ℂ) *
      η (τ : ℂ) := by
  have him : 0 < ((A 1 0 : ℂ) * τ + A 1 1).im := by
    simpa using mul_pos (by exact_mod_cast hc : (0 : ℝ) < A 1 0) τ.im_pos
  have hcop : IsCoprime (-A 1 1) (A 1 0) := (A.isCoprime_row 1).symm.neg_left
  have hsq : (-I * ((A 1 0 : ℂ) * τ + A 1 1)) ^ (1 / 2 : ℂ) =
      cexp (-(π * I / 4)) * Complex.sqrt ((A 1 0 : ℂ) * τ + A 1 1) := by
    rw [one_div, ← Complex.sqrt, Complex.sqrt_neg_I_mul him, Complex.sqrt_I_eq_exp,
      Complex.exp_neg]
  rw [TauCeti.ModularForm.eta_smul_of_c_pos A hc τ, hsq, etaMultiplier,
    dedekindSum_eq_tauCeti_dedekindSum hcop, TauCeti.dedekindSum_neg, ← mul_assoc,
    ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- `η(Aτ)²⁴ = (cτ + d)¹² η(τ)²⁴`. -/
private lemma eta_smul_pow_twentyFour (A : SL(2, ℤ)) (τ : ℍ) :
    η (A • τ : ℍ) ^ 24 = ((A 1 0 : ℂ) * τ + A 1 1) ^ 12 * η (τ : ℂ) ^ 24 := by
  have hg : (Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ) ∈ 𝒮ℒ :=
    MonoidHom.mem_range.mpr ⟨A, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hg τ
  have hs : (Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ) • τ = A • τ := rfl
  rw [hs] at h
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ) τ =
      (A 1 0 : ℂ) * τ + A 1 1 := by
    simp [denom, Matrix.SpecialLinearGroup.mapGL]
  rw [hd] at h
  simpa [CuspForm.coe_discriminant, ModularForm.discriminant] using h

/-- `η` is continuous on `ℍ`. -/
private lemma continuous_eta_upperHalfPlane : Continuous fun τ : ℍ => η (τ : ℂ) :=
  continuous_iff_continuousAt.mpr fun τ =>
    ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.im_pos).continuousAt).comp
      UpperHalfPlane.continuous_coe.continuousAt

/-- §23.18, last sentence: `η` is a modular function of level `1/2` for `SL(2, ℤ)`. -/
@[dlmf 23.18.E5]
theorem isModularFunction_eta : IsModularFunction ⊤ 1 ModularForm.eta := by
  refine ⟨?_, fun A _ => ?_⟩
  · have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalfPlaneSet
    exact (DifferentiableOn.analyticOnNhd (fun z hz =>
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt)
      hU).meromorphicOn
  set s : ℍ → ℂ := fun τ => ((A 1 0 : ℂ) * τ + A 1 1) ^ (1 / 2 : ℂ) with hs
  have hden : ∀ τ : ℍ, (A 1 0 : ℂ) * τ + A 1 1 ≠ 0 := fun τ => by
    have := denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ) τ
    simpa [denom, Matrix.SpecialLinearGroup.mapGL] using this
  have hs0 : ∀ τ, s τ ≠ 0 := fun τ => by
    simp only [hs]; exact cpow_ne_zero_iff.mpr (Or.inl (hden τ))
  have hη0 : ∀ τ : ℍ, η (τ : ℂ) ≠ 0 := fun τ => ModularForm.eta_ne_zero τ.im_pos
  set g : ℍ → ℂ := fun τ => η (A • τ : ℍ) / (s τ * η (τ : ℂ)) with hgdef
  have hg24 : ∀ τ, g τ ^ 24 = 1 := fun τ => by
    simp only [hgdef, div_pow, mul_pow, eta_smul_pow_twentyFour]
    have : s τ ^ 24 = ((A 1 0 : ℂ) * τ + A 1 1) ^ 12 := by
      simp only [hs]
      rw [← cpow_nat_mul]; norm_num
    rw [this, div_self (mul_ne_zero (pow_ne_zero _ (hden τ)) (pow_ne_zero _ (hη0 τ)))]
  have hscont : Continuous s := by
    by_cases hc : (A 1 0 : ℂ) = 0
    · simp only [hs, hc, zero_mul, zero_add]; exact continuous_const
    · refine continuous_iff_continuousAt.mpr fun τ => ?_
      have hslit : (A 1 0 : ℂ) * τ + A 1 1 ∈ Complex.slitPlane := by
        refine Or.inr ?_
        have hc' : (A 1 0 : ℝ) ≠ 0 := by exact_mod_cast (by exact_mod_cast hc : (A 1 0 : ℤ) ≠ 0)
        simp [hc', τ.im_pos.ne']
      exact (continuousAt_cpow_const hslit).comp (f := fun τ : ℍ => (A 1 0 : ℂ) * τ + A 1 1)
        ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).continuousAt
  have hgcont : Continuous g := by
    refine Continuous.div ?_ (hscont.mul continuous_eta_upperHalfPlane) fun τ =>
        mul_ne_zero (hs0 τ) (hη0 τ)
    have he : (fun τ : ℍ => η ((A • τ : ℍ) : ℂ)) = fun τ : ℍ => η (modularMobius A τ) :=
      funext fun τ => by rw [modularMobius_coe]
    rw [he]
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    have hpos : 0 < (modularMobius A τ).im := by rw [← modularMobius_coe]; exact (A • τ).im_pos
    refine (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hpos).continuousAt.comp
      (f := fun τ : ℍ => modularMobius A τ) ?_
    simp only [modularMobius]
    exact (((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).div
      ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const) hden).continuousAt
  have hT : IsDiscrete {w : ℂ | w ^ 24 = 1} := by
    refine Set.Finite.isDiscrete ?_
    have := Polynomial.finite_setOfPred_isRoot (p := (Polynomial.X ^ 24 - Polynomial.C (1 : ℂ)))
      (Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1)
    simpa [sub_eq_zero] using this
  have hconst : ∀ τ, g τ = g UpperHalfPlane.I := fun τ =>
    isPreconnected_univ.constant_of_mapsTo hT hgcont.continuousOn (fun τ _ => hg24 τ)
      (Set.mem_univ _) (Set.mem_univ _)
  refine ⟨g UpperHalfPlane.I, fun τ => ?_⟩
  rw [← hconst τ]
  simp only [hgdef, Int.cast_one]
  rw [show ((1 : ℂ) / 2) = 1 / 2 from rfl]
  field_simp [hs0 τ, hη0 τ]
  rfl

/-! ### §23.19 Interrelations -/

/-- `|e^{iπτ}| < 1` on `ℍ`. -/
private lemma norm_exp_pi_I_mul_lt_one (τ : ℍ) : ‖cexp (π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have : (↑π * I * (τ : ℂ)).re = -(π * (τ : ℂ).im) := by simp
  rw [this, neg_lt_zero]
  exact mul_pos Real.pi_pos τ.im_pos

/-- `η(2τ)² = θ₂(0|τ)η(τ)/2`. -/
private lemma eta_two_mul_sq (τ : ℍ) :
    η (2 * (τ : ℂ)) ^ 2 = jacobiThetaTwoTau 0 τ * η (τ : ℂ) / 2 := by
  set τ2 : ℍ := ⟨2 * (τ : ℂ), by simpa using τ.im_pos⟩
  obtain ⟨hm2, he2⟩ := eta_hasProd τ2
  obtain ⟨hm, he⟩ := eta_hasProd τ
  obtain ⟨mθ, eθ⟩ := jacobiThetaTwoNullTau_prod τ.im_pos
  set q := cexp (π * I * τ) with hq
  have hq2 : cexp (π * I * (τ2 : ℂ)) = q ^ 2 := by
    rw [hq, ← Complex.exp_nat_mul]; congr 1; simp [τ2]; ring
  rw [hq2] at hm2 he2
  have h2 : η (2 * (τ : ℂ)) = η (τ2 : ℂ) := rfl
  rw [h2, he2]
  simp only [jacobiThetaTwoNullTau] at eθ
  rw [eθ, he]
  have hprod := (mθ.hasProd.mul hm).tprod_eq
  have e1 : cexp (π * I * (τ2 : ℂ) / 12) ^ 2 = cexp (π * I * τ / 4) * cexp (π * I * τ / 12) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; simp [τ2]; ring
  rw [mul_pow, e1, ← hm2.multipliable.tprod_pow]
  rw [show ∀ a b c d : ℂ, 2 * a * c * (b * d) / 2 = a * b * (c * d) by intros; ring]
  congr 1
  rw [← hprod]
  refine tprod_congr fun n => ?_
  rw [← pow_mul, show 2 * (2 * (n + 1)) = 2 * (n + 1) * 2 by ring, pow_mul]
  ring

/-- `η(τ/2)² = θ₄(0|τ)η(τ)`. -/
private lemma eta_div_two_sq (τ : ℍ) :
    η ((τ : ℂ) / 2) ^ 2 = jacobiThetaFourTau 0 τ * η (τ : ℂ) := by
  set τh : ℍ := ⟨(τ : ℂ) / 2, by simpa using τ.im_pos⟩
  obtain ⟨hmh, heh⟩ := eta_hasProd τh
  obtain ⟨hm, he⟩ := eta_hasProd τ
  obtain ⟨-, eθ⟩ := jacobiThetaFourNullTau_prod τ.im_pos
  set q := cexp (π * I * τ) with hq
  have hqh : ∀ n : ℕ, cexp (π * I * (τh : ℂ)) ^ (2 * (n + 1)) = q ^ (n + 1) := by
    intro n
    rw [pow_mul, hq, ← Complex.exp_nat_mul]; congr 2; simp [τh]; ring
  simp_rw [hqh] at heh
  have h2 : η ((τ : ℂ) / 2) = η (τh : ℂ) := rfl
  have hq1 : ‖q‖ < 1 := norm_exp_pi_I_mul_lt_one τ
  have hA : Multipliable (fun k : ℕ => 1 - q ^ (2 * k + 1)) := by
    have hs : Summable (fun k : ℕ => -q ^ (2 * k + 1)) := by
      have : Summable (fun k : ℕ => q * (q ^ 2) ^ k) :=
        (summable_geometric_of_norm_lt_one (by rw [norm_pow]; nlinarith [norm_nonneg q])).mul_left q
      refine this.neg.congr fun k => ?_
      rw [← pow_mul, ← pow_succ']
    simpa [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hs
  have hB : Multipliable (fun k : ℕ => 1 - q ^ (2 * (k + 1))) := hm.multipliable
  have hsplit : ∏' n : ℕ, (1 - q ^ (n + 1)) =
      (∏' k : ℕ, (1 - q ^ (2 * k + 1))) * ∏' k : ℕ, (1 - q ^ (2 * (k + 1))) := by
    rw [← tprod_even_mul_odd (f := fun n : ℕ => 1 - q ^ (n + 1)) hA
      (by simpa [show ∀ k : ℕ, 2 * k + 1 + 1 = 2 * (k + 1) by intro k; ring] using hB)]
    congr 1
  have hθ : jacobiThetaFourTau 0 τ =
      (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) * (∏' k : ℕ, (1 - q ^ (2 * k + 1))) ^ 2 := by
    simp only [jacobiThetaFourNullTau] at eθ
    rw [eθ, ← (hB.hasProd.mul (hA.hasProd.pow 2)).tprod_eq]
  rw [h2, heh, hsplit, hθ, he]
  have e1 : cexp (π * I * (τh : ℂ) / 12) ^ 2 = cexp (π * I * τ / 12) := by
    rw [← Complex.exp_nat_mul]; congr 1; simp [τh]; ring
  rw [mul_pow, e1]
  ring

/-- DLMF 23.19.1: `λ(τ) = 16(η²(2τ)η(τ/2)/η³(τ))⁸`, `ℑτ > 0`. -/
@[dlmf 23.19.E1]
theorem modularLambda_eq_eta (τ : ℍ) :
    modularLambda τ = 16 * (η (2 * τ) ^ 2 * η ((τ : ℂ) / 2) / η (τ : ℂ) ^ 3) ^ 8 := by
  have hA := eta_two_mul_sq τ
  have hB := eta_div_two_sq τ
  have hC := eta_pow_three_eq_jacobiThetaOneDerivNullTau τ
  rw [jacobiThetaOneDerivNullTau_eq_mul τ.im_pos] at hC
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero τ.im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4 hC
  have hη : η (τ : ℂ) ≠ 0 := by
    intro h; rw [h] at hC
    exact mul_ne_zero (mul_ne_zero n2 n3) n4 (by linear_combination -2 * hC)
  rw [show (η (2 * τ) ^ 2 * η ((τ : ℂ) / 2) / η (τ : ℂ) ^ 3) ^ 8 =
      (η (2 * (τ : ℂ)) ^ 2) ^ 8 * (η ((τ : ℂ) / 2) ^ 2) ^ 4 / (η (τ : ℂ) ^ 3) ^ 8 by ring,
    hA, hB, hC, modularLambda]
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau]
  field_simp
  rw [show η (τ : ℂ) ^ 12 = (η (τ : ℂ) ^ 3) ^ 4 by ring, hC]
  ring

/-- DLMF 23.19.2: `J(τ) = (4/27)(1 - λ + λ²)³/(λ(1 - λ))²`, `ℑτ > 0`. -/
@[dlmf 23.19.E2]
theorem kleinJ_eq_modularLambda (τ : ℍ) :
    kleinJ τ = 4 / 27 * (1 - modularLambda τ + modularLambda τ ^ 2) ^ 3 /
      (modularLambda τ * (1 - modularLambda τ)) ^ 2 := by
  rw [← thetaKleinJ_eq_kleinJ, thetaKleinJ_eq_modularLambda]

/-- DLMF 23.19.3: `J(τ) = g₂³/(g₂³ - 27g₃²)` for the invariants of the lattice with generators
`1` and `τ` (half-periods `ω₁ = 1/2`, `ω₃ = τ/2`), `ℑτ > 0`. -/
@[dlmf 23.19.E3]
theorem kleinJ_eq_invariants (τ : ℍ) :
    kleinJ τ = (HalfPeriods.ofTau (1 / 2) (by norm_num) τ).g₂ ^ 3 /
      ((HalfPeriods.ofTau (1 / 2) (by norm_num) τ).g₂ ^ 3 -
        27 * (HalfPeriods.ofTau (1 / 2) (by norm_num) τ).g₃ ^ 2) := by
  rw [← thetaKleinJ_eq_kleinJ, thetaKleinJ_eq_invariants]

/-- §23.18 after 23.18.4: `J` is a modular function of level zero for `SL(2, ℤ)`.
Corrected from the printed DLMF statement: DLMF calls `J` a "modular form of level zero", but `J`
has a pole at `q = 0`, so it is not a modular form in the sense of DLMF 23.15(i) (which requires
analyticity at `q = 0`); it is a modular function. -/
@[dlmf 23.18.E4]
theorem isModularFunction_kleinJ : IsModularFunction ⊤ 0 (kleinJ ∘ ofComplex) := by
  refine ⟨ModularForm.analyticOnNhd_kleinJ_comp_ofComplex.meromorphicOn,
    fun A _ => ⟨1, fun τ => ?_⟩⟩
  simp only [Function.comp_apply, ofComplex_apply, Int.cast_zero, zero_div, cpow_zero, one_mul]
  exact ModularForm.kleinJ_smul A τ

open ModularForm in
/-- DLMF 23.19.4: `Δ = (2π)¹²η²⁴(τ)` for the lattice with generators `1` and `τ`, `ℑτ > 0`. -/
@[dlmf 23.19.E4]
theorem latticeDiscriminant_eq_eta (τ : ℍ) :
    latticeDiscriminant (HalfPeriods.ofTau (1 / 2) (by norm_num) τ).periodPair =
      (2 * π) ^ 12 * η (τ : ℂ) ^ 24 := by
  have h4 := G_ofTau_eq_two_mul_riemannZeta_mul_E τ (k := 4) (by norm_num)
  have h6 := G_ofTau_eq_two_mul_riemannZeta_mul_E τ (k := 6) (by norm_num)
  have hΔ := discriminant_eq_E₄_cube_sub_E₆_sq τ
  simp only [latticeDiscriminant, PeriodPair.g₂, PeriodPair.g₃]
  rw [h4, h6]
  have z4 : riemannZeta ((4 : ℕ) : ℂ) = π ^ 4 / 90 := by exact_mod_cast riemannZeta_four
  have z6 : riemannZeta ((6 : ℕ) : ℂ) = π ^ 6 / 945 := by exact_mod_cast riemannZeta_six_eq_pi_pow
  rw [z4, z6]
  have : η (τ : ℂ) ^ 24 = discriminant τ := rfl
  rw [this, hΔ]
  ring

open ModularForm Filter in
/-- DLMF 23.17.3: `η(i) = Γ(1/4)/(2π^{3/4})` and
`η(e^{πi/3}) = 3^{1/8}Γ(1/3)^{3/2}e^{πi/24}/(2π)`. -/
@[dlmf 23.17.E3]
theorem eta_special :
    η I = ((Real.Gamma (1 / 4) / (2 * π ^ (3 / 4 : ℝ)) : ℝ) : ℂ) ∧
      η (cexp (π * I / 3)) =
        ((3 ^ (1 / 8 : ℝ) * Real.Gamma (1 / 3) ^ (3 / 2 : ℝ) / (2 * π) : ℝ) : ℂ) *
        cexp (π * I / 24) := by
  have hπ := Real.pi_pos
  constructor
  · set H := HalfPeriods.ofTau (1 / 2) (by norm_num) upperHalfPlaneI
    have hL : H.IsLemniscatic := ⟨by simp [H], by simp [H], by simp [H, upperHalfPlaneI]; ring⟩
    obtain ⟨hg2, hg3⟩ := hL.invariants
    have hω : H.ω₁ = 1 / 2 := by simp [H]
    have hΔ := latticeDiscriminant_eq_eta upperHalfPlaneI
    obtain ⟨him, hre⟩ := eta_pos_of_re_eq_zero upperHalfPlaneI (by simp [upperHalfPlaneI])
    change latticeDiscriminant H.periodPair = _ at hΔ
    simp only [latticeDiscriminant] at hΔ
    change H.g₂ ^ 3 - 27 * H.g₃ ^ 2 = _ at hΔ
    rw [hg2, hg3, hω] at hΔ
    have hI : ((upperHalfPlaneI : ℍ) : ℂ) = I := rfl
    rw [hI] at hΔ him hre
    set x := (η I).re
    have hx : η I = (x : ℂ) := Complex.ext rfl (by simp [him])
    rw [hx] at hΔ ⊢
    congr 1
    have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
    have hp : 0 < π ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hπ _
    have hp24 : (π ^ (3 / 4 : ℝ)) ^ 24 = π ^ 18 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hπ.le]; norm_num
    refine (pow_left_inj₀ hre.le (by positivity) (by norm_num : (24 : ℕ) ≠ 0)).mp ?_
    have h24 : x ^ 24 = Real.Gamma (1 / 4) ^ 24 / (2 ^ 24 * π ^ 18) := by
      have : ((x ^ 24 : ℝ) : ℂ) = ((Real.Gamma (1 / 4) ^ 24 / (2 ^ 24 * π ^ 18) : ℝ) : ℂ) := by
        push_cast
        have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
        have h2π : (2 * (π : ℂ)) ^ 12 ≠ 0 := pow_ne_zero 12 (mul_ne_zero two_ne_zero hπc)
        rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hπc))]
        apply mul_left_cancel₀ h2π
        rw [show (2 * (π : ℂ)) ^ 12 * ((x : ℂ) ^ 24 * (2 ^ 24 * (π : ℂ) ^ 18)) =
          ((2 * (π : ℂ)) ^ 12 * (x : ℂ) ^ 24) * (2 ^ 24 * (π : ℂ) ^ 18) by ring, ← hΔ]
        field_simp
        ring
      exact_mod_cast this
    rw [h24, div_pow, mul_pow, hp24]
  · set ρ := cexp (π * I / 3) with hρ
    set H := HalfPeriods.ofTau (1 / 2) (by norm_num) upperHalfPlaneRho
    have h3 : H.ω₃ = ρ * H.ω₁ := by simp [H, upperHalfPlaneRho, hρ]; ring
    have hE : H.IsEquianharmonic := ⟨by simp [H], by simp [H], h3⟩
    obtain ⟨hg2, hg3⟩ := hE.invariants
    have hω : H.ω₁ = 1 / 2 := by simp [H]
    have hΔ := latticeDiscriminant_eq_eta upperHalfPlaneRho
    change latticeDiscriminant H.periodPair = _ at hΔ
    simp only [latticeDiscriminant] at hΔ
    change H.g₂ ^ 3 - 27 * H.g₃ ^ 2 = _ at hΔ
    rw [hg2, hg3, hω] at hΔ
    have hR : ((upperHalfPlaneRho : ℍ) : ℂ) = ρ := rfl
    rw [hR] at hΔ
    obtain ⟨hm, he⟩ := eta_hasProd upperHalfPlaneRho
    rw [hR] at hm he
    have hρv : ρ = (1 + Real.sqrt 3 * I) / 2 := by rw [hρ]; exact HalfPeriods.exp_pi_I_div_three_eq
    set r : ℝ := Real.exp (-(π * Real.sqrt 3)) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < π * Real.sqrt 3 := by positivity
      linarith)
    have hq2 : cexp (π * I * ρ) ^ 2 = ((-r : ℝ) : ℂ) := by
      rw [← Complex.exp_nat_mul, hρv, hr, ofReal_neg, ofReal_exp,
        show ((2 : ℕ) : ℂ) * (π * I * ((1 + Real.sqrt 3 * I) / 2)) =
          π * I + ((-(π * Real.sqrt 3) : ℝ) : ℂ) by push_cast; ring_nf; rw [I_sq]; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have hfac : ∀ n : ℕ, 1 - cexp (π * I * ρ) ^ (2 * (n + 1)) =
        ((1 - (-r) ^ (n + 1) : ℝ) : ℂ) := fun n => by
      rw [pow_mul, hq2]; push_cast; ring
    have hgpos : ∀ n : ℕ, 0 < 1 - (-r) ^ (n + 1) := fun n => by
      have h1 : (-r) ^ (n + 1) ≤ r ^ (n + 1) := by
        calc (-r) ^ (n + 1) ≤ |(-r) ^ (n + 1)| := le_abs_self _
          _ = r ^ (n + 1) := by rw [abs_pow, abs_neg, abs_of_pos hr0]
      have h2 : r ^ (n + 1) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
      linarith
    -- the product is a nonnegative real
    set P := ∏' n : ℕ, (1 - cexp (π * I * ρ) ^ (2 * (n + 1)))
    have hS : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)
    have hPS : P.im = 0 ∧ 0 ≤ P.re := by
      refine hS.mem_of_tendsto hm.tendsto_prod_nat (Eventually.of_forall fun N => ?_)
      have hN : (∏ n ∈ Finset.range N, (1 - cexp (π * I * ρ) ^ (2 * (n + 1)))) =
          ((∏ n ∈ Finset.range N, (1 - (-r) ^ (n + 1)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun n _ => hfac n
      rw [Set.mem_ofPred_eq, hN, ofReal_im, ofReal_re]
      exact ⟨rfl, (Finset.prod_pos fun n _ => hgpos n).le⟩
    have hexp : cexp (π * I * ρ / 12) =
        cexp (π * I / 24) * ((Real.exp (-(π * Real.sqrt 3) / 24) : ℝ) : ℂ) := by
      rw [ofReal_exp, ← Complex.exp_add, hρv]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
    set w : ℂ := ((Real.exp (-(π * Real.sqrt 3) / 24) : ℝ) : ℂ) * P with hw
    have hηw : η ρ = cexp (π * I / 24) * w := by rw [he, hexp, hw]; ring
    have hwim : w.im = 0 := by rw [hw, mul_im, ofReal_re, ofReal_im, hPS.1]; ring
    have hwre : 0 ≤ w.re := by
      simp only [hw, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (Real.exp_pos _).le hPS.2
    have hη0 : η ρ ≠ 0 := ModularForm.eta_ne_zero (by rw [hρv]; simp)
    set x := w.re
    have hwx : w = (x : ℂ) := Complex.ext rfl (by simp [hwim])
    have hx0 : x ≠ 0 := by
      intro h0; apply hη0; rw [hηw, hwx, h0]; simp
    have hx : 0 < x := lt_of_le_of_ne hwre (Ne.symm hx0)
    rw [hηw, hwx, mul_comm]
    congr 1
    congr 1
    have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
    refine (pow_left_inj₀ hx.le (by positivity) (by norm_num : (24 : ℕ) ≠ 0)).mp ?_
    have h24c : cexp (π * I / 24) ^ 24 = -1 := by
      rw [← Complex.exp_nat_mul, show ((24 : ℕ) : ℂ) * (π * I / 24) = π * I by push_cast; ring,
        Complex.exp_pi_mul_I]
    rw [hηw, hwx, mul_pow (cexp _) (x : ℂ), h24c] at hΔ
    have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    have h24 : x ^ 24 = 27 * Real.Gamma (1 / 3) ^ 36 / (2 * π) ^ 24 := by
      have : ((x ^ 24 : ℝ) : ℂ) = ((27 * Real.Gamma (1 / 3) ^ 36 / (2 * π) ^ 24 : ℝ) : ℂ) := by
        push_cast
        rw [eq_div_iff (pow_ne_zero _ (mul_ne_zero two_ne_zero hπc))]
        have h2π : (2 * (π : ℂ)) ^ 12 ≠ 0 := pow_ne_zero 12 (mul_ne_zero two_ne_zero hπc)
        apply mul_left_cancel₀ h2π
        rw [show (2 * (π : ℂ)) ^ 12 * ((x : ℂ) ^ 24 * (2 * (π : ℂ)) ^ 24) =
          -((2 * (π : ℂ)) ^ 12 * (-1 * (x : ℂ) ^ 24)) * (2 * (π : ℂ)) ^ 24 by ring, ← hΔ]
        field_simp
        ring
      exact_mod_cast this
    have h3 : ((3 : ℝ) ^ (1 / 8 : ℝ)) ^ 24 = 27 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hG3 : (Real.Gamma (1 / 3) ^ (3 / 2 : ℝ)) ^ 24 = Real.Gamma (1 / 3) ^ 36 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG.le]; norm_num
    rw [h24, div_pow, mul_pow (3 ^ (1 / 8 : ℝ) : ℝ), h3, hG3]

end DLMF.Weierstrass
