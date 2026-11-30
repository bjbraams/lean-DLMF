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

/-!
# General modular functions, `λ`, `J` and `η`

The nome and modulus relations of §23.15, the theta formula for `J`, the product and series
of `η`, and the special values and product of `λ` (DLMF §§23.15–23.17).

## Main results

* `nome_eq_modulus`, `modulus_eq_theta`: DLMF 23.15.1–23.15.2.
* `kleinJ_eq_jacobiTheta`: the theta-function formula for `J` (DLMF 23.15.7).
* `eta_hasProd`, `eta_pow_three_eq_theta`, `eta_hasSum`: DLMF 23.17.8, 23.15.9, 23.17.6.
* `modularLambda_special`, `kleinJ_special`: values at `i` and `e^{πi/3}`
  (DLMF 23.17.1–23.17.2).

* `modularLambda_hasProd`: DLMF 23.17.7; the `q`-expansions 23.17.4–23.17.5 are in
  `DLMF.Weierstrass.ModularExpansions`.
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

/-! ### §23.15(i) General modular functions -/

/-- DLMF 23.15.1: the nome of the modulus `k` is `q = exp(-πK'(k)/K(k)) = e^{iπτ}` with
`τ = iK'(k)/K(k)` (stated for every complex `k`, with the project's principal `K`, `K'`). -/
@[dlmf 23.15.E1]
theorem nome_eq_modulus (k : ℂ) :
    jacobiNome k = cexp (-(π * completeEllipticKPrime k / completeEllipticK k)) ∧
      jacobiNome k = cexp (π * I * jacobiTau k) :=
  ⟨rfl, jacobiNome_eq_exp_tau k⟩

/-- DLMF 23.15.2: for `k` in the modulus domain of DLMF 22.2 (`ℜk > 0`, and `k < 1` if `k` is
real) and `τ = iK'(k)/K(k)`, `k = θ₂²(0|τ)/θ₃²(0|τ)` and `k' = θ₄²(0|τ)/θ₃²(0|τ)`. -/
@[dlmf 23.15.E2]
theorem modulus_eq_theta {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    k = jacobiThetaTwoTau 0 (jacobiTau k) ^ 2 / jacobiThetaThreeTau 0 (jacobiTau k) ^ 2 ∧
      jacobiComodulus k =
        jacobiThetaFourTau 0 (jacobiTau k) ^ 2 / jacobiThetaThreeTau 0 (jacobiTau k) ^ 2 := by
  obtain ⟨h1, h2, -⟩ := jacobi_inversion_k hk
  exact ⟨h1.symm, h2.symm⟩

/-! ### §23.15(ii) `λ(τ)`, `J(τ)`, `η(τ)` -/

/-- `e^{2πiτ} = (e^{iπτ})²`. -/
private lemma exp_two_pi_I_mul_eq_sq (τ : ℂ) : cexp (2 * π * I * τ) = cexp (π * I * τ) ^ 2 := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- DLMF 23.17.8: `η(τ) = q^{1/12} ∏_{n≥1} (1 - q^{2n})` with `q^{1/12} = e^{iπτ/12}`,
`ℑτ > 0`; the product converges. -/
@[dlmf 23.17.E8]
theorem eta_hasProd (τ : ℍ) :
    HasProd (fun n : ℕ ↦ 1 - cexp (π * I * τ) ^ (2 * (n + 1)))
        (∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * (n + 1)))) ∧
      η (τ : ℂ) = cexp (π * I * τ / 12) *
        ∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * (n + 1))) := by
  have hq : ∀ n : ℕ, cexp (π * I * τ) ^ (2 * (n + 1)) = cexp (2 * π * I * τ) ^ (n + 1) := by
    intro n
    rw [pow_mul, exp_two_pi_I_mul_eq_sq]
  simp_rw [hq]
  refine ⟨(ModularForm.multipliable_one_sub_pow ?_).hasProd, ?_⟩
  · rw [Complex.norm_exp]
    rw [Real.exp_lt_one_iff]
    have : (2 * π * I * (τ : ℂ)).re = -(2 * π * τ.im) := by simp
    rw [this]
    have := τ.im_pos
    have := Real.pi_pos
    nlinarith
  · rw [ModularForm.eta, Function.Periodic.qParam]
    simp_rw [ModularForm.eta_q_eq_pow]
    congr 2
    push_cast
    ring

/-- `η³ = θ₁'(0|τ)/2`. -/
lemma eta_pow_three_eq_jacobiThetaOneDerivNullTau (τ : ℍ) : η (τ : ℂ) ^ 3 =
    jacobiThetaOneDerivNullTau τ / 2 := by
  obtain ⟨hm, he⟩ := eta_hasProd τ
  obtain ⟨-, h1, -⟩ := jacobiThetaOneDerivNullTau_prod (τ := (τ : ℂ)) τ.im_pos
  rw [he, mul_pow, ← hm.multipliable.tprod_pow, h1, ← exp_nat_mul]
  push_cast
  ring_nf

/-- Regrouping an infinite product in blocks of three. -/
private lemma tprod_blocks_three {f : ℕ → ℂ} (hf : Multipliable f)
    (hg : Multipliable (fun k : ℕ => f (3 * k) * f (3 * k + 1) * f (3 * k + 2))) :
    ∏' k : ℕ, (f (3 * k) * f (3 * k + 1) * f (3 * k + 2)) = ∏' n, f n := by
  have t1 := hg.hasProd.tendsto_prod_nat
  have h3 : Filter.Tendsto (fun N : ℕ => 3 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  have t2 := hf.hasProd.tendsto_prod_nat.comp h3
  have e : ∀ N : ℕ, ∏ i ∈ Finset.range (3 * N), f i =
      ∏ k ∈ Finset.range N, (f (3 * k) * f (3 * k + 1) * f (3 * k + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ]
      ring
  simp only [Function.comp_def, e] at t2
  exact tendsto_nhds_unique t1 t2

/-- `η(τ) = e^{iπτ/12} θ₃(π(1 + τ)/2 | 3τ)`. -/
private lemma eta_eq_exp_mul_jacobiThetaThreeTau (τ : ℍ) :
    η (τ : ℂ) = cexp (π * I * τ / 12) * jacobiThetaThreeTau (π * (1 + τ) / 2) (3 * τ) := by
  have hτ' : 0 < (3 * (τ : ℂ)).im := by simpa using τ.im_pos
  obtain ⟨-, hm3, ht⟩ := jacobiThetaThreeTau_triple_product ((1 + τ) / 2) hτ'
  obtain ⟨hm, he⟩ := eta_hasProd τ
  set q := cexp (π * I * τ) with hq
  have hq0 : q ≠ 0 := exp_ne_zero _
  have hQ : cexp (π * I * (3 * τ)) = q ^ 3 := by rw [hq, ← exp_nat_mul]; congr 1; push_cast; ring
  have hz : cexp (π * I * ((1 + τ) / 2)) ^ 2 = -q := by
    rw [← exp_nat_mul, hq, show ((2 : ℕ) : ℂ) * (π * I * ((1 + τ) / 2)) = π * I + π * I * τ by
      push_cast; ring, exp_add, exp_pi_mul_I]; ring
  rw [hQ, hz] at hm3 ht
  rw [show π * ((1 + (τ : ℂ)) / 2) = π * (1 + τ) / 2 by ring] at ht
  set f : ℕ → ℂ := fun n => 1 - q ^ (2 * (n + 1)) with hf
  have key : ∀ k : ℕ, (1 - (q ^ 3) ^ (2 * (k + 1))) * (1 + (q ^ 3) ^ (2 * k + 1) * -q) *
      (1 + (q ^ 3) ^ (2 * k + 1) * (-q)⁻¹) = f (3 * k) * f (3 * k + 1) * f (3 * k + 2) := by
    intro k
    simp only [hf]
    have : (q ^ 3) ^ (2 * k + 1) * (-q)⁻¹ = -q ^ (6 * k + 2) := by
      field_simp; ring
    rw [this]; ring
  simp_rw [key] at hm3 ht
  rw [ht, tprod_blocks_three hm.multipliable hm3, he]

/-- The right-hand side `(θ₂⁸ + θ₃⁸ + θ₄⁸)³/(54 θ₁'⁸)` of DLMF 23.15.7. -/
def thetaKleinJ (τ : ℂ) : ℂ :=
  (jacobiThetaTwoNullTau τ ^ 8 + jacobiThetaThreeNullTau τ ^ 8 + jacobiThetaFourNullTau τ ^ 8) ^ 3 /
    (54 * jacobiThetaOneDerivNullTau τ ^ 8)

/-- `J` and `λ` in terms of `A = θ₂⁴`, `C = θ₄⁴` (with `θ₃⁴ = A + C`). -/
private lemma thetaKleinJ_eq_jacobiThetaNull {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwoNullTau τ ^ 4 ≠ 0 ∧ jacobiThetaFourNullTau τ ^ 4 ≠ 0 ∧
    jacobiThetaTwoNullTau τ ^ 4 + jacobiThetaFourNullTau τ ^ 4 ≠ 0 ∧
    thetaKleinJ τ = ((jacobiThetaTwoNullTau τ ^ 4) ^ 2 +
        (jacobiThetaTwoNullTau τ ^ 4 + jacobiThetaFourNullTau τ ^ 4) ^ 2 +
        (jacobiThetaFourNullTau τ ^ 4) ^ 2) ^ 3 /
      (54 * (jacobiThetaTwoNullTau τ ^ 4) ^ 2 *
        (jacobiThetaTwoNullTau τ ^ 4 + jacobiThetaFourNullTau τ ^ 4) ^ 2 *
        (jacobiThetaFourNullTau τ ^ 4) ^ 2) ∧
    modularLambda τ = jacobiThetaTwoNullTau τ ^ 4 /
      (jacobiThetaTwoNullTau τ ^ 4 + jacobiThetaFourNullTau τ ^ 4) := by
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero hτ
  have hJ := jacobiThetaNull_fourth_power τ hτ
  have h3 : jacobiThetaThreeNullTau τ ^ 4 ≠ 0 := pow_ne_zero _ n3
  refine ⟨pow_ne_zero _ n2, pow_ne_zero _ n4, hJ ▸ h3, ?_, ?_⟩
  · rw [thetaKleinJ, jacobiThetaOneDerivNullTau_eq_mul hτ, ← hJ]
    ring
  · rw [modularLambda, ← hJ]

/-- The algebraic identity behind DLMF 23.19.2. -/
private lemma thetaKleinJ_modularLambda_algebra {A C : ℂ} (hA : A ≠ 0) (hC : C ≠ 0)
    (hAC : A + C ≠ 0) :
    (A ^ 2 + (A + C) ^ 2 + C ^ 2) ^ 3 / (54 * A ^ 2 * (A + C) ^ 2 * C ^ 2) =
      4 / 27 * (1 - A / (A + C) + (A / (A + C)) ^ 2) ^ 3 /
        (A / (A + C) * (1 - A / (A + C))) ^ 2 := by
  have h1 : 1 - A / (A + C) = C / (A + C) := by field_simp; ring
  rw [h1]
  field_simp
  ring

/-- DLMF 23.19.2 for the theta form of `J`. -/
lemma thetaKleinJ_eq_modularLambda (τ : ℍ) :
    thetaKleinJ τ = 4 / 27 * (1 - modularLambda τ + modularLambda τ ^ 2) ^ 3 /
      (modularLambda τ * (1 - modularLambda τ)) ^ 2 := by
  obtain ⟨hA, hC, hAC, hJ, hl⟩ := thetaKleinJ_eq_jacobiThetaNull (τ := (τ : ℂ)) τ.im_pos
  rw [hJ, hl]
  exact thetaKleinJ_modularLambda_algebra hA hC hAC

/-- DLMF 23.19.3 for the theta form of `J`. -/
lemma thetaKleinJ_eq_invariants (τ : ℍ) :
    thetaKleinJ τ = (HalfPeriods.ofTau (1 / 2) (by norm_num) τ).g₂ ^ 3 /
      ((HalfPeriods.ofTau (1 / 2) (by norm_num) τ).g₂ ^ 3 -
        27 * (HalfPeriods.ofTau (1 / 2) (by norm_num) τ).g₃ ^ 2) := by
  set H := HalfPeriods.ofTau (1 / 2) (by norm_num) τ
  have hτH : H.tau = τ := by
    simp only [HalfPeriods.tau, H, HalfPeriods.ofTau_ω₁, HalfPeriods.ofTau_ω₃]; field_simp
  obtain ⟨hA, hC, hAC, hJ, -⟩ := thetaKleinJ_eq_jacobiThetaNull (τ := (τ : ℂ)) τ.im_pos
  obtain ⟨d3, d2⟩ := H.e_one_sub_e_three_and_e_one_sub_e_two
  have hj := jacobiThetaNull_fourth_power τ τ.im_pos
  simp only [jacobiThetaThreeNullTau, jacobiThetaFourNullTau, jacobiThetaTwoNullTau]
      at hj hJ hA hC hAC
  rw [hτH] at d3 d2
  rw [hj] at d3
  have hs := H.e_sum
  have hD : H.g₂ ^ 3 - 27 * H.g₃ ^ 2 =
      16 * (H.e 2 - H.e 3) ^ 2 * (H.e 3 - H.e 1) ^ 2 * (H.e 1 - H.e 2) ^ 2 :=
    H.latticeDiscriminant_eq
  rw [hD, hJ]
  set A := jacobiThetaTwoTau 0 τ ^ 4
  set C := jacobiThetaFourTau 0 τ ^ 4
  set c := (π / (2 * H.ω₁)) ^ 2
  have hc : c ≠ 0 := by
    simp only [c, H, HalfPeriods.ofTau_ω₁]
    have := Real.pi_ne_zero
    exact pow_ne_zero _ (div_ne_zero (by exact_mod_cast this) (by norm_num))
  have e1 : H.e 1 = c * (2 * C + A) / 3 := by linear_combination (d3 + d2 + hs) / 3
  have e2 : H.e 2 = H.e 1 - c * C := by linear_combination -d2
  have e3 : H.e 3 = H.e 1 - c * (A + C) := by linear_combination -d3
  have hg : H.g₂ = 2 / 3 * c ^ 2 * (A ^ 2 + (A + C) ^ 2 + C ^ 2) := by
    rw [H.g₂_eq_e.1, e2, e3, e1]; ring
  have f1 : H.e 2 - H.e 3 = c * A := by rw [e2, e3]; ring
  have f2 : H.e 3 - H.e 1 = -(c * (A + C)) := by rw [e3]; ring
  rw [hg, f1, f2, d2]
  field_simp
  ring

open ModularForm EisensteinSeries in
/-- The theta form of `J` is `E₄³/(E₄³ - E₆²)`. -/
lemma thetaKleinJ_eq_kleinJ (τ : ℍ) : thetaKleinJ τ = kleinJ τ := by
  rw [thetaKleinJ_eq_invariants]
  set L0 := (HalfPeriods.ofTau (1 / 2) (by norm_num) τ).periodPair
  have z4 : riemannZeta ((4 : ℕ) : ℂ) = π ^ 4 / 90 := by exact_mod_cast riemannZeta_four
  have z6 : riemannZeta ((6 : ℕ) : ℂ) = π ^ 6 / 945 := by exact_mod_cast riemannZeta_six_eq_pi_pow
  have ha : L0.g₂ = 4 * π ^ 4 / 3 * E₄ τ := by
    rw [PeriodPair.g₂, G_ofTau_eq_two_mul_riemannZeta_mul_E τ (k := 4) (by norm_num), z4]; ring
  have hb : L0.g₃ = 8 * π ^ 6 / 27 * E₆ τ := by
    rw [PeriodPair.g₃, G_ofTau_eq_two_mul_riemannZeta_mul_E τ (k := 6) (by norm_num), z6]; ring
  have hD := E₄_cube_sub_E₆_sq_ne_zero τ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [HalfPeriods.g₂, HalfPeriods.g₃]
  rw [ha, hb, ModularForm.kleinJ,
    show (4 * π ^ 4 / 3 * E₄ τ) ^ 3 - 27 * (8 * π ^ 6 / 27 * E₆ τ) ^ 2 =
    64 * (π : ℂ) ^ 12 / 27 * (E₄ τ ^ 3 - E₆ τ ^ 2) by ring]
  rw [div_eq_div_iff (mul_ne_zero (by simp [hπ]) hD) hD]
  ring

/-- DLMF 23.15.7: `J(τ) = (θ₂⁸(0|τ) + θ₃⁸(0|τ) + θ₄⁸(0|τ))³/(54 θ₁'(0|τ)⁸)`, `ℑτ > 0`. -/
@[dlmf 23.15.E7]
theorem kleinJ_eq_jacobiTheta (τ : ℍ) :
    kleinJ τ = (jacobiThetaTwoNullTau τ ^ 8 + jacobiThetaThreeNullTau τ ^ 8 +
        jacobiThetaFourNullTau τ ^ 8) ^ 3 / (54 * jacobiThetaOneDerivNullTau τ ^ 8) :=
  (thetaKleinJ_eq_kleinJ τ).symm

/-- The lattice of an equianharmonic `H` is invariant under multiplication by `e^{πi/3}`. -/
private lemma mem_lattice_iff_div_exp_pi_I_div_three {H : HalfPeriods}
    (h3 : H.ω₃ = cexp (π * I / 3) * H.ω₁) :
    ∀ z, z ∈ H.lattice ↔ z / cexp (π * I / 3) ∈ H.lattice := by
  set ρ := cexp (π * I / 3) with hρ
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, HalfPeriods.exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  have hρi : ρ⁻¹ = 1 - ρ := by
    apply inv_eq_of_mul_eq_one_right; linear_combination -hρ2
  intro z
  simp only [H.mem_lattice_iff, h3]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m + n, -m, ?_⟩
    rw [div_eq_mul_inv, hρi]; push_cast; linear_combination (-2 * n * H.ω₁) * hρ2
  · rintro ⟨m, n, hmn⟩
    refine ⟨-n, m + n, ?_⟩
    have : z = ρ * (2 * m * H.ω₁ + 2 * n * (ρ * H.ω₁)) := by rw [← hmn]; field_simp
    rw [this]; push_cast; linear_combination (2 * n * H.ω₁) * hρ2

/-- The point `i` of `ℍ`. -/
@[expose]
def upperHalfPlaneI : ℍ := ⟨I, by simp⟩

/-- The point `e^{πi/3}` of `ℍ`. -/
@[expose]
noncomputable def upperHalfPlaneRho : ℍ := ⟨cexp (π * I / 3), by
  rw [HalfPeriods.exp_pi_I_div_three_eq]; simp⟩

/-- DLMF 23.15.9: for `ℑτ > 0`, `η(τ)³ = θ₁'(0|τ)/2` (the unitCube root of DLMF being the branch
fixed by the second equality) and `η(τ) = e^{iπτ/12} θ₃(π(1 + τ)/2 | 3τ)`; `η` is Mathlib's
Dedekind eta function `ModularForm.eta`. -/
@[dlmf 23.15.E9]
theorem eta_pow_three_eq_theta (τ : ℍ) :
    η (τ : ℂ) ^ 3 = jacobiThetaOneDerivNullTau τ / 2 ∧
      η (τ : ℂ) = cexp (π * I * τ / 12) * jacobiThetaThreeTau (π * (1 + τ) / 2) (3 * τ) := by
  exact ⟨eta_pow_three_eq_jacobiThetaOneDerivNullTau τ, eta_eq_exp_mul_jacobiThetaThreeTau τ⟩

/-- 23.15.9, branch statement: on the positive imaginary axis `η` is real and positive. -/
@[dlmf 23.15.E9]
theorem eta_pos_of_re_eq_zero (τ : ℍ) (hτ : (τ : ℂ).re = 0) :
    (η (τ : ℂ)).im = 0 ∧ 0 < (η (τ : ℂ)).re := by
  set t := (τ : ℂ).im
  have ht : 0 < t := τ.im_pos
  have hτI : (τ : ℂ) = I * t := Complex.ext (by simpa using hτ) (by simp [t])
  -- reality
  obtain ⟨hm, he⟩ := eta_hasProd τ
  have hq : cexp (π * I * τ) = ((Real.exp (-(π * t)) : ℝ) : ℂ) := by
    rw [hτI, ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
  have hq12 : cexp (π * I * τ / 12) = ((Real.exp (-(π * t) / 12) : ℝ) : ℂ) := by
    rw [hτI, ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
  rw [hq] at hm he
  rw [hq12] at he
  have hc := hm.map (starRingEnd ℂ) continuous_conj
  have hfix : (starRingEnd ℂ) ∘ (fun n : ℕ => 1 - ((Real.exp (-(π * t)) : ℝ) : ℂ) ^ (2 * (n + 1))) =
      fun n : ℕ => 1 - ((Real.exp (-(π * t)) : ℝ) : ℂ) ^ (2 * (n + 1)) := by
    funext n; simp only [Function.comp_apply, map_sub, map_one, map_pow, conj_ofReal]
  rw [hfix] at hc
  have hP := hc.unique hm
  have hreal : (starRingEnd ℂ) (η (τ : ℂ)) = η (τ : ℂ) := by
    rw [he, map_mul, conj_ofReal, hP]
  have him : (η (τ : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hreal
  refine ⟨him, ?_⟩
  -- positivity from η³ = θ₂θ₃θ₄/2
  have h3 := eta_pow_three_eq_jacobiThetaOneDerivNullTau τ
  rw [jacobiThetaOneDerivNullTau_eq_mul (τ := (τ : ℂ)) τ.im_pos] at h3
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at h3
  have t2 : jacobiThetaTwoTau 0 (τ : ℂ) =
      ((jacobiThetaFourImag (1 / t) / Real.sqrt t : ℝ) : ℂ) := by
    rw [hτI, jacobiThetaTwoTau_zero_I_mul_eq_div_sqrt ht]
  have t3 : jacobiThetaThreeTau 0 (τ : ℂ) = (jacobiThetaThreeImag t : ℂ) :=
      by rw [hτI, jacobiThetaThreeTau_zero_I_mul_eq_imag]
  have t4 : jacobiThetaFourTau 0 (τ : ℂ) = (jacobiThetaFourImag t : ℂ) :=
      by rw [hτI, jacobiThetaFourTau_zero_I_mul_eq_imag]
  rw [t2, t3, t4] at h3
  have hA := jacobiThetaTwoImag_pos ht
  have hB := one_le_jacobiThetaThreeImag ht
  have hC := jacobiThetaFourImag_pos ht
  have hη : η (τ : ℂ) = ((η (τ : ℂ)).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hη] at h3
  have h3r : (η (τ : ℂ)).re ^ 3 = jacobiThetaFourImag (1 / t) / Real.sqrt t *
      jacobiThetaThreeImag t * jacobiThetaFourImag t / 2 := by
    exact_mod_cast h3
  have hpos : 0 < jacobiThetaFourImag (1 / t) / Real.sqrt t * jacobiThetaThreeImag t *
      jacobiThetaFourImag t / 2 := by
    have := jacobiThetaFourImag_pos (t := 1 / t) (by positivity)
    have := Real.sqrt_pos.mpr ht
    positivity
  by_contra hn
  push Not at hn
  have : (η (τ : ℂ)).re ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hn
  linarith

/-! ### §23.17 Elementary properties -/

/-- DLMF 23.17.1: `λ(i) = 1/2` and `λ(e^{πi/3}) = e^{πi/3}`. -/
@[dlmf 23.17.E1]
theorem modularLambda_special :
    modularLambda I = 1 / 2 ∧ modularLambda (cexp (π * I / 3)) = cexp (π * I / 3) := by
  constructor
  · set H := HalfPeriods.ofTau (1 / 2) (by norm_num) upperHalfPlaneI
    have hL : H.IsLemniscatic := ⟨by simp [H], by simp [H], by simp [H, upperHalfPlaneI]; ring⟩
    have hτ : H.tau = I := hL.tau
    rw [modularLambda_eq_modulus_sq, ← hτ, ← HalfPeriods.modulus, H.modulus_sq_eq.1]
    exact hL.modulus_sq
  · set ρ := cexp (π * I / 3) with hρ
    set H := HalfPeriods.ofTau (1 / 2) (by norm_num) upperHalfPlaneRho
    have h3 : H.ω₃ = ρ * H.ω₁ := by simp [H, upperHalfPlaneRho, hρ]; ring
    have hτ : H.tau = ρ := by
      rw [HalfPeriods.tau, h3, mul_div_assoc, div_self H.ω₁_ne_zero, mul_one]
    have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
    have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    have hρ2 : ρ ^ 2 = ρ - 1 := by
      rw [hρ, HalfPeriods.exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
    have hp := H.weierstrassP_mul_of_lattice_invariant ρ hρ0
        (mem_lattice_iff_div_exp_pi_I_div_three h3)
    have e3 : H.e 3 = ρ⁻¹ ^ 2 * H.e 1 := by
      rw [HalfPeriods.e, HalfPeriods.e, HalfPeriods.halfPeriod_three, HalfPeriods.halfPeriod_one,
        h3, hp]
    have e2 : H.e 2 = ρ⁻¹ ^ 2 * H.e 3 := by
      have h1 := hp (ρ * H.ω₁)
      have hper : H.weierstrassP (ρ * (ρ * H.ω₁)) = H.weierstrassP H.ω₂ := by
        have hz : ρ * (ρ * H.ω₁) = -H.ω₂ - 2 * H.halfPeriod 1 := by
          rw [HalfPeriods.halfPeriod_one, HalfPeriods.ω₂, h3]; linear_combination H.ω₁ * hρ2
        have := H.weierstrassP_add_two_mul_halfPeriod (-H.ω₂ - 2 * H.halfPeriod 1) (j := 1)
          (by simp)
        rw [hz, ← this, show -H.ω₂ - 2 * H.halfPeriod 1 + 2 * H.halfPeriod 1 = -H.ω₂ by ring]
        exact H.periodPair.weierstrassP_neg H.ω₂
      have : H.e 3 = H.weierstrassP (ρ * H.ω₁) := by
        rw [HalfPeriods.e, HalfPeriods.halfPeriod_three, h3]
      rw [this, ← h1, hper]; rfl
    obtain ⟨-, -, d13⟩ := H.e_distinct
    have he1 : H.e 1 ≠ 0 := by
      intro h0; apply d13; rw [e3, h0]; ring
    rw [modularLambda_eq_modulus_sq, ← hτ, ← HalfPeriods.modulus, H.modulus_sq_eq.1, e2, e3]
    have hρ3 : ρ ^ 3 = -1 := by linear_combination (ρ + 1) * hρ2
    have hden : 1 - ρ⁻¹ ^ 2 ≠ 0 := by
      intro h0
      have h1 : ρ ^ 2 = 1 := by field_simp at h0; linear_combination h0
      have h2 : ρ = 2 := by linear_combination h1 - hρ2
      rw [h2] at h1; norm_num at h1
    have hne : H.e 1 - ρ⁻¹ ^ 2 * H.e 1 ≠ 0 := by
      rw [show H.e 1 - ρ⁻¹ ^ 2 * H.e 1 = (1 - ρ⁻¹ ^ 2) * H.e 1 by ring]
      exact mul_ne_zero hden he1
    have hi : ρ⁻¹ = 1 - ρ := by
      apply inv_eq_of_mul_eq_one_right; linear_combination -hρ2
    rw [div_eq_iff hne, hτ, hi]
    linear_combination (H.e 1 * (ρ ^ 2 - 2 * ρ)) * hρ2

/-- DLMF 23.17.2: `J(i) = 1` and `J(e^{πi/3}) = 0`. -/
@[dlmf 23.17.E2]
theorem kleinJ_special : kleinJ upperHalfPlaneI = 1 ∧ kleinJ upperHalfPlaneRho = 0 := by
  obtain ⟨l1, l2⟩ := modularLambda_special
  refine ⟨?_, ?_⟩
  · have := thetaKleinJ_eq_modularLambda upperHalfPlaneI
    simp only [show ((upperHalfPlaneI : ℍ) : ℂ) = I from rfl] at this
    rw [← thetaKleinJ_eq_kleinJ, show ((upperHalfPlaneI : ℍ) : ℂ) = I from rfl, this, l1]
    norm_num
  · have := thetaKleinJ_eq_modularLambda upperHalfPlaneRho
    simp only [show ((upperHalfPlaneRho : ℍ) : ℂ) = cexp (π * I / 3) from rfl] at this
    have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    have hρ2 : cexp (π * I / 3) ^ 2 = cexp (π * I / 3) - 1 := by
      rw [HalfPeriods.exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
    rw [← thetaKleinJ_eq_kleinJ, show ((upperHalfPlaneRho : ℍ) : ℂ) = cexp (π * I / 3) from rfl,
      this, l2, show 1 - cexp (π * I / 3) + cexp (π * I / 3) ^ 2 = 0 by
      linear_combination hρ2]
    simp

/-- DLMF 23.17.6: `η(τ) = ∑_{n∈ℤ} (-1)ⁿ q^{(6n+1)²/12}` with `q^{(6n+1)²/12} = e^{iπτ(6n+1)²/12}`,
for `ℑτ > 0` (Euler's pentagonal number theorem). -/
@[dlmf 23.17.E6]
theorem eta_hasSum (τ : ℍ) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * cexp (π * I * τ * (6 * n + 1) ^ 2 / 12)) (η (τ : ℂ)) := by
  have hτ' : 0 < (3 * (τ : ℂ)).im := by simpa using τ.im_pos
  obtain ⟨hs, -, -⟩ := jacobiThetaThreeTau_triple_product ((1 + τ) / 2) hτ'
  rw [eta_eq_exp_mul_jacobiThetaThreeTau, show π * (1 + (τ : ℂ)) / 2 = π * ((1 + τ) / 2) by ring]
  convert hs.mul_left (cexp (π * I * τ / 12)) using 1
  funext n
  rw [← exp_int_mul, ← exp_int_mul, ← exp_add, ← exp_add,
    show (-1 : ℂ) = cexp (π * I) from exp_pi_mul_I.symm, ← exp_int_mul, ← exp_add]
  congr 1
  push_cast
  ring

/-- DLMF 23.17.7: `λ(τ) = 16q ∏_{n≥1} ((1 + q^{2n})/(1 + q^{2n-1}))⁸`, `q = e^{iπτ}`, `ℑτ > 0`. -/
@[dlmf 23.17.E7]
theorem modularLambda_hasProd (τ : ℍ) :
    HasProd (fun n : ℕ ↦ ((1 + cexp (π * I * τ) ^ (2 * (n + 1))) /
        (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 8)
      (modularLambda τ / (16 * cexp (π * I * τ))) := by
  set q := cexp (π * I * τ) with hq
  have hτ := τ.im_pos
  obtain ⟨m2, e2⟩ := jacobiThetaTwoNullTau_prod hτ
  obtain ⟨m3, e3⟩ := jacobiThetaThreeNullTau_prod hτ
  obtain ⟨-, n3, -⟩ := jacobiThetaNullTau_ne_zero hτ
  have hq1 : ‖q‖ < 1 := by
    rw [hq, Complex.norm_exp, Real.exp_lt_one_iff]
    have : (↑π * I * (τ : ℂ)).re = -(π * (τ : ℂ).im) := by simp
    rw [this, neg_lt_zero]
    exact mul_pos Real.pi_pos hτ
  have hx : ∀ k : ℕ, 1 - q ^ (2 * (k + 1)) ≠ 0 := fun k h => by
    have h1 : q ^ (2 * (k + 1)) = 1 := by linear_combination -h
    have := congrArg norm h1
    rw [norm_pow, norm_one] at this
    exact absurd this (pow_lt_one₀ (norm_nonneg _) hq1 (by omega)).ne
  have hP3 : ∏' k : ℕ, ((1 - q ^ (2 * (k + 1))) * (1 + q ^ (2 * k + 1)) ^ 2) ≠ 0 := by
    rw [← e3]; exact n3
  have h := (m2.hasProd.pow 4).div₀ (m3.hasProd.pow 4) (pow_ne_zero 4 hP3)
  have hq4 : cexp (π * I * τ / 4) ^ 4 = q := by
    rw [← Complex.exp_nat_mul, hq]; congr 1; push_cast; ring
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  convert h using 1
  · funext k
    rw [← div_pow, mul_div_mul_left _ _ (hx k), div_pow, div_pow, ← pow_mul, ← pow_mul]
  · rw [modularLambda, e2, ← e3, mul_pow, mul_pow, hq4]
    field_simp
    ring

end DLMF.Weierstrass
