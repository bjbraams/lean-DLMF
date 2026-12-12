/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Pochhammer
public import DLMF.Theta.Basic.Definitions
import DLMF.QSeries.Identities
import DLMF.Theta.Basic.Periodicity
import DLMF.Theta.Basic.Series
import DLMF.QSeries.Basic.SeriesProperties
import DLMF.QSeries.Basic.PochhammerProperties
import DLMF.Elliptic.Basic.ThetaPeriodicity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexValues

/-!
# Theta functions: natural boundary and zeros (DLMF §20.2(ii), §20.2(iv))

The natural boundary `Im τ = 0`, the `z`-zeros of the four theta functions, from Jacobi's
triple product, and the nonvanishing of the theta constants. The nome forms, Fourier series,
quasi-periodicity, half-period translations and analyticity of DLMF §20.2(i)–(iii) are in
`DLMF.Theta.Basic.Series`, `DLMF.Theta.Basic.Periodicity` and `DLMF.Theta.Basic.Analytic`.

## Main results

* `jacobiThetaThreeTau_natural_boundary`: the natural boundary `Im τ = 0` (DLMF §20.2(ii)).
* `jacobiThetaThreeTau_eq_qPochhammerInf`: Jacobi's triple product in theta form.
* `jacobiThetaOneTau_lattice_eq_zero`: `θ₁` vanishes at the lattice points.
* `jacobiThetaTau_eq_zero_iff`: the `z`-zeros of the theta functions (DLMF §20.2(iv)).
* `jacobiThetaNullTau_ne_zero`: `θ₂(0|τ), θ₃(0|τ), θ₄(0|τ) ≠ 0` for `Im τ > 0`.
-/

public section

open Complex
open scoped Real

noncomputable section

namespace DLMF.Theta

open DLMF.Elliptic DLMF.QSeries Filter Topology

/-! ### Helpers: the triple product in theta form -/

/-- Jacobi's triple product for `θ₃`: with `E = e^{iπτ}`, `Q = E²`, `w = e^{2iz}`,
`θ₃(z|τ) = (Q;Q)_∞ (-Ew;Q)_∞ (-E/w;Q)_∞`. -/
theorem jacobiThetaThreeTau_eq_qPochhammerInf (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaThreeTau z τ =
      qPochhammerInf (cexp (π * I * τ) ^ 2) (cexp (π * I * τ) ^ 2) *
        qPochhammerInf (-(cexp (π * I * τ) * cexp (2 * I * z))) (cexp (π * I * τ) ^ 2) *
        qPochhammerInf (-(cexp (π * I * τ) * (cexp (2 * I * z))⁻¹)) (cexp (π * I * τ) ^ 2) := by
  set E := cexp (π * I * τ) with hE
  set w := cexp (2 * I * z) with hw
  have hEne : E ≠ 0 := exp_ne_zero _
  have hwne : w ≠ 0 := exp_ne_zero _
  have hQn : ‖E ^ 2‖ < 1 := by
    rw [norm_pow]
    have h := norm_nome_lt_one hτ
    nlinarith [norm_nonneg E]
  have hZ : -(E * w) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hEne hwne)
  have hdiv : E ^ 2 / -(E * w) = -(E * w⁻¹) := by field_simp
  have h := DLMF.QSeries.jacobi_triple_product hQn hZ
  rw [hdiv] at h
  rw [h, jacobiThetaThreeTau_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [TripleProduct.cpow_tri, neg_eq_neg_one_mul (E * w), mul_zpow, mul_zpow,
    show (-1 : ℂ) ^ n * (E ^ 2) ^ TripleProduct.tri n * ((-1) ^ n * (E ^ n * w ^ n)) =
      ((-1) * (-1) : ℂ) ^ n * ((E ^ 2) ^ TripleProduct.tri n * E ^ n * w ^ n) by
        rw [mul_zpow]; ring,
    show ((-1 : ℂ) * -1) = 1 by norm_num, one_zpow, one_mul]
  have ht : ((TripleProduct.tri n : ℤ) : ℂ) * 2 = n * (n - 1) := by
    exact_mod_cast TripleProduct.tri_mul_two n
  have hsq : cexp (π * I * τ) ^ 2 = cexp (2 * (π * I * τ)) := by
    rw [← exp_nat_mul]; norm_num
  rw [hE, hw, hsq, exp_zpow_eq_exp_intCast_mul, exp_zpow_eq_exp_intCast_mul,
      exp_zpow_eq_exp_intCast_mul, ← exp_add, ← exp_add]
  congr 1
  linear_combination (-(π * I * τ)) * ht

/-- A `q`-Pochhammer product with a vanishing factor vanishes. -/
private lemma qPochhammerInf_eq_zero_of_factor {a q : ℂ} (hq : ‖q‖ < 1) {k : ℕ}
    (hk : 1 - a * q ^ k = 0) :
    qPochhammerInf a q = 0 := by
  have ht := tendsto_qPochhammer (w := a) hq
  have hev : ∀ᶠ n in atTop, qPochhammer a q n = 0 := by
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [qPochhammer_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hn) hk
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

/-- The `q`-Pochhammer product vanishes exactly when one of its factors does (`|q| < 1`). -/
private lemma qPochhammerInf_eq_zero_iff {a q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf a q = 0 ↔ ∃ k : ℕ, 1 - a * q ^ k = 0 := by
  constructor
  · intro h
    by_contra hne
    exact qPochhammerInf_ne_zero hq (fun n hn => hne ⟨n, hn⟩) h
  · rintro ⟨k, hk⟩
    exact qPochhammerInf_eq_zero_of_factor hq hk

/-- Transport of `HasProd` along a pointwise equality of factors. -/
theorem hasProd_congr_of_eq {f g : ℕ → ℂ} {a : ℂ} (h : HasProd f a) (hfg : ∀ k, f k = g k) :
    HasProd g a := by
  have : f = g := funext hfg
  exact this ▸ h

/-- `e^{2iz} + e^{-2iz} = 2 cos 2z`. -/
theorem exp_two_I_mul_add_inv (z : ℂ) : cexp (2 * I * z) + (cexp (2 * I * z))⁻¹ = 2 *
    cos (2 * z) := by
  rw [← exp_neg, cos, show 2 * z * I = 2 * I * z by ring, show -(2 * z) * I = -(2 * I * z) by ring]
  ring

/-! ### §20.2(iv) `z`-zeros -/

/-- DLMF §20.2(iv): the lattice points `(m + nτ)π` are zeros of `θ₁(z|τ)` (for every `τ`). -/
theorem jacobiThetaOneTau_lattice_eq_zero (τ : ℂ) (m n : ℤ) :
    jacobiThetaOneTau ((m + n * τ) * π) τ = 0 := by
  have h0 : jacobiThetaOneTau 0 τ = 0 := by
    have := jacobiThetaOneTau_neg 0 τ
    rw [neg_zero] at this
    exact CharZero.eq_neg_self_iff.mp this
  have := jacobiThetaOneTau_add_lattice 0 τ m n
  rw [zero_add, h0, mul_zero] at this
  exact this

/-- `1 + e^x = 0` iff `x = iπ + 2πim` for some integer `m`. -/
private lemma one_add_exp_eq_zero_iff (x : ℂ) :
    1 + cexp x = 0 ↔ ∃ m : ℤ, x = π * I + m * (2 * π * I) := by
  rw [add_eq_zero_iff_eq_neg', ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]

/-- `2i ≠ 0`. -/
private lemma two_I_ne_zero : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero

/-- The zeros of `θ₃(z|τ)` (DLMF §20.2(iv)), from the triple product. -/
private lemma jacobiThetaThreeTau_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiThetaThreeTau z τ = 0 ↔ ∃ m n : ℤ, z = (m + 1 / 2 + (n + 1 / 2) * τ) * π := by
  have hQn := norm_nome_sq_lt_one hτ
  have hA : qPochhammerInf (cexp (π * I * τ) ^ 2) (cexp (π * I * τ) ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hQn hQn
  have hQk : ∀ k : ℕ, (cexp (π * I * τ) ^ 2) ^ k = cexp (k * (2 * (π * I * τ))) := fun k => by
    rw [← exp_nat_mul, ← exp_nat_mul]; push_cast; ring_nf
  rw [jacobiThetaThreeTau_eq_qPochhammerInf z hτ]
  simp only [mul_eq_zero, hA, false_or]
  rw [qPochhammerInf_eq_zero_iff hQn, qPochhammerInf_eq_zero_iff hQn]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · rw [hQk, sub_eq_add_neg, neg_mul, neg_neg, ← exp_add, ← exp_add,
        one_add_exp_eq_zero_iff] at hk
      obtain ⟨m, hm⟩ := hk
      refine ⟨m, -((k : ℤ) + 1), ?_⟩
      apply mul_left_cancel₀ two_I_ne_zero
      push_cast
      linear_combination hm
    · rw [hQk, sub_eq_add_neg, neg_mul, neg_neg, ← exp_neg, ← exp_add, ← exp_add,
        one_add_exp_eq_zero_iff] at hk
      obtain ⟨m, hm⟩ := hk
      refine ⟨-m - 1, k, ?_⟩
      apply mul_left_cancel₀ two_I_ne_zero
      push_cast
      linear_combination -hm
  · rintro ⟨m, n, rfl⟩
    rcases le_or_gt 0 n with hn | hn
    · right
      lift n to ℕ using hn
      refine ⟨n, ?_⟩
      rw [hQk, sub_eq_add_neg, neg_mul, neg_neg, ← exp_neg, ← exp_add, ← exp_add,
        one_add_exp_eq_zero_iff]
      refine ⟨-m - 1, ?_⟩
      push_cast
      ring
    · left
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      subst hk
      refine ⟨k, ?_⟩
      rw [hQk, sub_eq_add_neg, neg_mul, neg_neg, ← exp_add, ← exp_add,
        one_add_exp_eq_zero_iff]
      refine ⟨m, ?_⟩
      push_cast
      ring

/-- DLMF §20.2(iv): for `Im τ > 0` the `z`-zeros of `θ₁, θ₂, θ₃, θ₄` are exactly
`(m + nτ)π`, `(m + 1/2 + nτ)π`, `(m + 1/2 + (n + 1/2)τ)π`, `(m + (n + 1/2)τ)π`. -/
@[dlmf 20.2.iv]
theorem jacobiThetaTau_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (jacobiThetaOneTau z τ = 0 ↔ ∃ m n : ℤ, z = (m + n * τ) * π) ∧
    (jacobiThetaTwoTau z τ = 0 ↔ ∃ m n : ℤ, z = (m + 1 / 2 + n * τ) * π) ∧
    (jacobiThetaThreeTau z τ = 0 ↔ ∃ m n : ℤ, z = (m + 1 / 2 + (n + 1 / 2) * τ) * π) ∧
    (jacobiThetaFourTau z τ = 0 ↔ ∃ m n : ℤ, z = (m + (n + 1 / 2) * τ) * π) := by
  have h3 : ∀ z : ℂ, jacobiThetaThreeTau z τ = 0 ↔
      ∃ m n : ℤ, z = (m + 1 / 2 + (n + 1 / 2) * τ) * π := fun z =>
          jacobiThetaThreeTau_eq_zero_iff hτ z
  refine ⟨?_, ?_, h3 z, ?_⟩
  · rw [jacobiThetaOneTau, neg_eq_zero, jacobiThetaTwoTau, mul_eq_zero, h3]
    simp only [exp_ne_zero, false_or]
    refine exists₂_congr fun m n => ?_
    constructor <;> intro h <;> linear_combination h
  · rw [jacobiThetaTwoTau, mul_eq_zero, h3]
    simp only [exp_ne_zero, false_or]
    refine exists₂_congr fun m n => ?_
    constructor <;> intro h <;> linear_combination h
  · rw [jacobiThetaFourTau, h3]
    refine exists₂_congr fun m n => ?_
    constructor <;> intro h <;> linear_combination h

/-- A lattice-type point `(a + bτ)π` with real `a, b` vanishes only if `a = b = 0` (`Im τ > 0`). -/
theorem eq_zero_of_lattice_point_eq_zero {τ : ℂ} (hτ : 0 < τ.im) {a b : ℝ}
    (h : 0 = ((a : ℂ) + b * τ) * π) :
    a = 0 ∧ b = 0 := by
  have h' : (a : ℂ) + b * τ = 0 := by
    rcases mul_eq_zero.mp h.symm with h | h
    · exact h
    · exact absurd h Complex.ofReal_pi_ne_zero
  have him := congrArg Complex.im h'
  have hre := congrArg Complex.re h'
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_add, zero_im, add_re, mul_re,
    zero_mul, sub_zero, zero_re] at him hre
  have hb : b = 0 := by
    rw [add_zero] at him
    rcases mul_eq_zero.mp him with h | h
    · exact h
    · exact absurd h hτ.ne'
  subst hb
  simp at hre
  exact ⟨hre, rfl⟩

/-- `θ₂(0|τ), θ₃(0|τ), θ₄(0|τ) ≠ 0` for `Im τ > 0` (from the zeros of §20.2(iv)). -/
theorem jacobiThetaNullTau_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwoNullTau τ ≠ 0 ∧ jacobiThetaThreeNullTau τ ≠ 0 ∧ jacobiThetaFourNullTau τ ≠ 0 := by
  have hz := jacobiThetaTau_eq_zero_iff hτ 0
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨m, n, hmn⟩ := hz.2.1.mp h
    have := eq_zero_of_lattice_point_eq_zero hτ (a := m + 1 / 2) (b := n) (by push_cast; exact hmn)
    have h2 : (2 * m + 1 : ℝ) = 0 := by linarith [this.1]
    exact absurd (by exact_mod_cast h2 : (2 * m + 1 : ℤ) = 0) (by omega)
  · obtain ⟨m, n, hmn⟩ := hz.2.2.1.mp h
    have := eq_zero_of_lattice_point_eq_zero hτ (a := m + 1 / 2) (b := n + 1 / 2)
        (by push_cast; exact hmn)
    have h2 : (2 * m + 1 : ℝ) = 0 := by linarith [this.1]
    exact absurd (by exact_mod_cast h2 : (2 * m + 1 : ℤ) = 0) (by omega)
  · obtain ⟨m, n, hmn⟩ := hz.2.2.2.mp h
    have := eq_zero_of_lattice_point_eq_zero hτ (a := m) (b := n + 1 / 2) (by push_cast; exact hmn)
    have h2 : (2 * n + 1 : ℝ) = 0 := by linarith [this.2]
    exact absurd (by exact_mod_cast h2 : (2 * n + 1 : ℤ) = 0) (by omega)

/-! ### §20.2(ii) The natural boundary -/

/-- Translated Gaussian on the integer lattice with width parameter s. -/
private def cuspGaussian (x s : ℝ) (m : ℤ) : ℝ :=
  Real.exp (-(Real.pi * ((m : ℝ) - x) ^ 2 / s))

/-- Bound the transformed cusp kernel by a translated Gaussian sum. -/
private theorem thetaCusp_transform_bound {s : ℝ} (hs : 0 < s) (x r : ℝ) :
    Summable (cuspGaussian x s) ∧
      ‖jacobiTheta₂ ((x : ℂ) + I * (s : ℂ) * r) (I * s)‖ ≤
        (Real.sqrt s)⁻¹ * (Real.exp (Real.pi * s * r ^ 2) * ∑' m : ℤ, cuspGaussian x s m) := by
  let T : ℂ := I * s
  let Z : ℂ := (x : ℂ) + I * (s : ℂ) * r
  let P : ℂ := cexp (-π * I * Z ^ 2 / T)
  let F (m : ℤ) : ℂ := P * jacobiTheta₂_term m (Z / T) (-1 / T)
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have ht : -1 / T = I / (s : ℂ) := by
    dsimp only [T]
    field_simp [I_ne_zero, hsC]
    linear_combination -I_sq
  have hz : Z / T = (r : ℂ) - I * ((x / s : ℝ) : ℂ) := by
    dsimp only [Z, T]
    push_cast
    field_simp [I_ne_zero, hsC]
    linear_combination (x : ℂ) * I_sq
  have hp : -π * I * Z ^ 2 / T = -π * Z ^ 2 / (s : ℂ) := by
    dsimp only [T]
    field_simp [I_ne_zero, hsC]
  have hnorm (m : ℤ) : ‖F m‖ = Real.exp (Real.pi * s * r ^ 2) * cuspGaussian x s m := by
    dsimp only [F, P, cuspGaussian]
    rw [jacobiTheta₂_term, ← Complex.exp_add, Complex.norm_exp, ← Real.exp_add, ht, hz, hp]
    congr 1
    have hre : (2 : ℂ).re = 2 := by norm_num
    have him : (2 : ℂ).im = 0 := by norm_num
    simp only [add_re, div_ofReal_re, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      zero_mul, mul_zero, sub_zero, zero_sub, mul_one, sub_re, pow_two, Z, add_im, mul_im,
      intCast_re, intCast_im, div_ofReal_im, hre, him, sub_im]
    field_simp [hs.ne']
    ring_nf
  have htpos : 0 < (-1 / T).im := by
    rw [ht, div_ofReal_im, I_im]
    exact one_div_pos.mpr hs
  have hS : Summable (fun m => ‖F m‖) := by
    simpa only [F, norm_mul] using
      (summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff _ _).mpr htpos)).mul_left ‖P‖
  have he : Real.exp (Real.pi * s * r ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  have hg : Summable (cuspGaussian x s) := by
    refine (hS.div_const (Real.exp (Real.pi * s * r ^ 2))).congr fun m => ?_
    rw [hnorm, mul_comm, mul_div_cancel_right₀ _ he]
  refine ⟨hg, ?_⟩
  have hT : -I * T = (s : ℂ) := by dsimp only [T]; linear_combination -(s : ℂ) * I_sq
  have hroot : (-I * T) ^ (1 / 2 : ℂ) = Real.sqrt s := by
    rw [hT, Real.sqrt_eq_rpow]
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using
      (Complex.ofReal_cpow (x := s) hs.le (1 / 2 : ℝ)).symm
  have hv : jacobiTheta₂ Z T = 1 / (Real.sqrt s : ℂ) * ∑' m : ℤ, F m := by
    rw [jacobiTheta₂_functional_equation, hroot, jacobiTheta₂, mul_assoc]
    simp only [F, P, tsum_mul_left]
  change ‖jacobiTheta₂ Z T‖ ≤ _
  rw [hv, one_div, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑' m : ℤ, ‖F m‖ := norm_tsum_le_tsum_norm hS
    _ = _ := by simp only [hnorm, tsum_mul_left]

/-- A noninteger real number has positive distance from the integers. -/
private theorem exists_pos_le_abs_sub_int {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) :
    ∃ d : ℝ, 0 < d ∧ ∀ m : ℤ, d ≤ |(m : ℝ) - x| := by
  let k := ⌊x⌋
  have h₁ : (k : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx k).symm
  have h₂ : x < ((k + 1 : ℤ) : ℝ) := by
    simpa only [Int.cast_add, Int.cast_one] using Int.lt_floor_add_one x
  refine ⟨min (x - k) (((k + 1 : ℤ) : ℝ) - x), lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂), ?_⟩
  intro m
  rcases le_or_gt m k with hm | hm
  · have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
    rw [abs_of_nonpos (sub_nonpos.mpr (hm'.trans h₁.le))]
    exact (min_le_left _ _).trans (by linarith)
  · have hm' : ((k + 1 : ℤ) : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonneg (sub_nonneg.mpr (h₂.le.trans hm'))]
    exact (min_le_right _ _).trans (by linarith)

/-- Uniform bound for the translated Gaussian series at scale two. -/
private theorem cuspGaussian_tsum_bound {x d s : ℝ} (hd : 0 < d) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hx : ∀ m : ℤ, d ≤ |(m : ℝ) - x|) :
    (∑' m : ℤ, cuspGaussian x s m) ≤
      Real.exp (-(Real.pi * d ^ 2 / 2) / s) * ∑' m : ℤ, cuspGaussian x 2 m := by
  rw [← tsum_mul_left]
  apply (thetaCusp_transform_bound hs x 0).1.tsum_le_tsum _
    ((thetaCusp_transform_bound two_pos x 0).1.mul_left _)
  intro m
  have hp := pow_le_pow_left₀ hd.le (hx m) 2
  rw [sq_abs] at hp
  have hπ := mul_le_mul_of_nonneg_left hp Real.pi_pos.le
  have hM := mul_le_mul_of_nonneg_right hs₁ (by positivity :
    0 ≤ Real.pi * ((m : ℝ) - x) ^ 2 / 2)
  rw [cuspGaussian, cuspGaussian, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_right _ hs
  simp only [add_mul, neg_mul, div_mul_cancel₀ _ hs.ne']
  linarith

/-- Limit of the transformed theta kernel on approach to the cusp. -/
private theorem tendsto_thetaCusp_kernel {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) (r : ℝ) :
    Tendsto (fun s : ℝ => jacobiTheta₂ ((x : ℂ) + I * (s : ℂ) * r) (I * s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d, hd, hx'⟩ := exists_pos_le_abs_sub_int hx
  let c := Real.pi * d ^ 2 / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hsmall : Tendsto (fun s : ℝ => (Real.sqrt s)⁻¹ * Real.exp (-c / s)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) c hc).comp
      tendsto_inv_nhdsGT_zero
    refine h.congr' ?_
    exact Eventually.of_forall fun s => by
      change (s⁻¹) ^ (1 / 2 : ℝ) * Real.exp (-c * s⁻¹) =
        (Real.sqrt s)⁻¹ * Real.exp (-c / s)
      rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, div_eq_mul_inv]
  let M := ∑' m : ℤ, cuspGaussian x 2 m
  have hcont : ContinuousAt (fun s : ℝ => Real.exp (Real.pi * s * r ^ 2) * M) 0 :=
    (by fun_prop)
  have hlimit : Tendsto
      (fun s : ℝ => ((Real.sqrt s)⁻¹ * Real.exp (-c / s)) * (Real.exp (Real.pi * s * r ^ 2) * M))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hsmall.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  apply squeeze_zero_norm' _ hlimit
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
  calc
    _ ≤ (Real.sqrt s)⁻¹ * (Real.exp (Real.pi * s * r ^ 2) * ∑' m : ℤ, cuspGaussian x s m) :=
      (thetaCusp_transform_bound hs.1 x r).2
    _ ≤ (Real.sqrt s)⁻¹ * (Real.exp (Real.pi * s * r ^ 2) * (Real.exp (-c / s) * M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (cuspGaussian_tsum_bound hd hs.1 hs.2.le hx') (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

-- The identity n² ≡ n (mod 2) puts both cusp parities in the same argument.
-- Splitting into residue classes then leaves one common real shift in the theta factors.
/-- Decompose the theta series at a rational cusp into residue classes. -/
private theorem jacobiTheta₂_cusp_split (x : ℝ) (a : ℤ) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) :
    jacobiTheta₂ x ((a : ℂ) / N + I * t) =
      let T : ℂ := (N : ℂ) ^ 2 * (I * t)
      let Z : ℝ := (N : ℝ) * x + (a : ℝ) * N / 2
      ∑ r : Fin N, jacobiTheta₂_term (r : ℕ) x ((a : ℂ) / N + I * t) *
        jacobiTheta₂ ((Z : ℂ) + T * ((r : ℕ) / (N : ℂ))) T := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let T : ℂ := (N : ℂ) ^ 2 * (I * t)
  let Z : ℝ := (N : ℝ) * x + (a : ℝ) * N / 2
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have him : ((a : ℂ) / N + I * t).im = t := by
    rw [add_im, ← ofReal_intCast, ← ofReal_natCast, ← ofReal_div, ofReal_im,
      zero_add, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
  have hsum : Summable (fun k : ℤ => jacobiTheta₂_term k x ((a : ℂ) / N + I * t)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by rw [him]; exact ht)
  have hperiod (u : ℂ) (b : ℤ) : cexp (u + b * (2 * π * I)) = cexp u := by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  change jacobiTheta₂ x ((a : ℂ) / N + I * t) = ∑ r : Fin N, _
  rw [jacobiTheta₂, TauCeti.tsum_int_eq_sum_fin_tsum hsum N]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hterm (k : ℤ) :
      jacobiTheta₂_term (k * N + (r : ℕ)) x ((a : ℂ) / N + I * t) =
        jacobiTheta₂_term (r : ℕ) x ((a : ℂ) / N + I * t) *
          jacobiTheta₂_term k ((Z : ℂ) + T * ((r : ℕ) / (N : ℂ))) T := by
    obtain ⟨b, hb⟩ := Int.even_mul_pred_self k
    have hb' : (k : ℂ) * ((k : ℂ) - 1) = b + b := by exact_mod_cast hb
    rw [jacobiTheta₂_term, jacobiTheta₂_term, jacobiTheta₂_term, ← Complex.exp_add,
      ← hperiod _ (-(a * ((N : ℤ) * b + k * (r : ℕ))))]
    congr 1
    dsimp only [T, Z]
    push_cast
    field_simp [hN0]
    linear_combination ((a : ℂ) * (N : ℂ) ^ 2) * hb'
  rw [tsum_congr hterm, tsum_mul_left, ← jacobiTheta₂]

/-- Limit of the theta function along a vertical path to a rational cusp. -/
private theorem tendsto_jacobiTheta₂_cusp {x : ℝ} {a : ℤ} {N : ℕ} (hN : 0 < N)
    (hx : ∀ m : ℤ, (N : ℝ) * x + (a : ℝ) * N / 2 ≠ m) :
    Tendsto (fun t : ℝ => jacobiTheta₂ x ((a : ℂ) / N + I * t)) (𝓝[>] 0) (𝓝 0) := by
  let T (t : ℝ) : ℂ := (N : ℂ) ^ 2 * (I * t)
  let Z : ℝ := (N : ℝ) * x + (a : ℝ) * N / 2
  let C (r : Fin N) (t : ℝ) := jacobiTheta₂_term (r : ℕ) x ((a : ℂ) / N + I * t)
  let Y (r : Fin N) (t : ℝ) :=
    C r t * jacobiTheta₂ ((Z : ℂ) + T t * ((r : ℕ) / (N : ℂ))) (T t)
  have hscale : Tendsto (fun t : ℝ => (N : ℝ) ^ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : ContinuousAt (fun t : ℝ => (N : ℝ) ^ 2 * t) 0 := by fun_prop
      simpa only [mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos (pow_pos (Nat.cast_pos.mpr hN) _) ht
  have hY (r : Fin N) : Tendsto (Y r) (𝓝[>] 0) (𝓝 0) := by
    have hC : ContinuousAt (C r) 0 := by
      unfold C jacobiTheta₂_term
      fun_prop
    have hK := (tendsto_thetaCusp_kernel hx ((r : ℕ) / (N : ℝ))).comp hscale
    have hT (t : ℝ) : T t = I * (((N : ℝ) ^ 2 * t : ℝ) : ℂ) := by
      dsimp only [T]
      push_cast
      ring
    simpa only [Y, Function.comp_apply, hT, ofReal_div, ofReal_natCast, mul_zero] using
      (hC.tendsto.mono_left nhdsWithin_le_nhds).mul hK
  have hsum : Tendsto (fun t => ∑ r : Fin N, Y r t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin N)) (fun r _ => hY r)
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (jacobiTheta₂_cusp_split x a hN ht).symm

-- With odd denominator, switching the numerator parity shifts the real argument
-- by a half-integer modulo integers. Choose the shift without a zero Gaussian exponent.
/-- Choose a cusp numerator satisfying the nonresonance condition. -/
private theorem exists_thetaCusp_numerator (x u : ℝ) {N : ℕ} (hN : Odd N) :
    ∃ a : ℤ, x < (a : ℝ) / N ∧ (a : ℝ) / N ≤ x + 2 / N ∧
      ∀ m : ℤ, (N : ℝ) * u + (a : ℝ) * N / 2 ≠ m := by
  classical
  let p : ℤ := if ∃ m : ℤ, (N : ℝ) * u = m then 1 else 0
  let A := ⌊((N : ℝ) * x - (p : ℝ)) / 2⌋ + 1
  let a := 2 * A + p
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN.pos
  have hlo : ((N : ℝ) * x - (p : ℝ)) / 2 < (A : ℝ) := by
    simpa only [A, Int.cast_add, Int.cast_one] using
      Int.lt_floor_add_one (((N : ℝ) * x - (p : ℝ)) / 2)
  have hhi : (A : ℝ) ≤ ((N : ℝ) * x - (p : ℝ)) / 2 + 1 := by
    simp only [A, Int.cast_add, Int.cast_one]
    exact add_le_add_left (Int.floor_le _) 1
  refine ⟨a, (lt_div_iff₀ hn).mpr ?_, (div_le_iff₀ hn).mpr ?_, ?_⟩
  · dsimp only [a]
    push_cast
    linarith
  · rw [add_mul, div_mul_cancel₀ _ hn.ne']
    dsimp only [a]
    push_cast
    linarith
  · by_cases hu : ∃ m : ℤ, (N : ℝ) * u = m
    · obtain ⟨k, hk⟩ := hu
      have hp : p = 1 := ite_eq_left ⟨k, hk⟩
      have ha : Odd a := ⟨A, by dsimp only [a]; rw [hp]⟩
      have hN' : Odd (N : ℤ) := by
        obtain ⟨n, hn'⟩ := hN
        exact ⟨n, by exact_mod_cast hn'⟩
      obtain ⟨j, hj⟩ := ha.mul hN'
      intro m hm
      rw [hk] at hm
      have he : a * (N : ℤ) = 2 * (m - k) := by
        exact_mod_cast (by linarith : (a : ℝ) * N = 2 * ((m : ℝ) - k))
      omega
    · have hp : p = 0 := ite_eq_right hu
      intro m hm
      apply hu
      refine ⟨m - A * (N : ℤ), ?_⟩
      dsimp only [a] at hm
      rw [hp] at hm
      push_cast at hm ⊢
      linarith

/-- Accumulate zeros using the values at real cusps. -/
private theorem frequently_zero_of_theta_real_cusps {x z : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hx : (x : ℂ) ∈ U) (hf : ContinuousOn f U)
    (hagree : ∀ τ ∈ U, 0 < τ.im → f τ = jacobiThetaThreeTau (z : ℂ) τ) :
    ∃ᶠ τ in 𝓝[≠] (x : ℂ), f τ = 0 := by
  let N (n : ℕ) := 2 * n + 1
  have hNo (n : ℕ) : Odd (N n) := ⟨n, rfl⟩
  choose a haL haU ha using
    fun n => exists_thetaCusp_numerator x (z / π) (hNo n)
  let v (n : ℕ) : ℝ := (a n : ℝ) / N n
  have hN : Tendsto (fun n : ℕ => (N n : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine ((tendsto_atTop.1 ht) b).mono fun n hn => hn.trans ?_
    exact_mod_cast (by dsimp only [N]; omega : n ≤ N n)
  have hbound : Tendsto (fun n : ℕ => (2 : ℝ) / N n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hN.inv_tendsto_atTop.const_mul (2 : ℝ)
  have hv : Tendsto v atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
    exact Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (haL n))]
      exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using haU n)
  have hvC : Tendsto (fun n => (v n : ℂ)) atTop (𝓝 (x : ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp hv
  have hv' : Tendsto (fun n => (v n : ℂ)) atTop (𝓝[≠] (x : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hvC
      (Eventually.of_forall fun n => fun he => (haL n).ne (ofReal_injective he).symm)
  apply hv'.frequently
  apply Eventually.frequently
  filter_upwards [hvC.eventually (hU.mem_nhds hx)] with n hn
  have hc : ContinuousAt (fun t : ℝ => (v n : ℂ) + I * t) 0 := by fun_prop
  have hp : Tendsto (fun t : ℝ => (v n : ℂ) + I * t) (𝓝[>] 0) (𝓝 (v n : ℂ)) := by
    simpa only [ofReal_zero, mul_zero, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hg := (hf.continuousAt (hU.mem_nhds hn)).tendsto.comp hp
  have ht := tendsto_jacobiTheta₂_cusp (hNo n).pos (ha n)
  apply tendsto_nhds_unique hg
  refine ht.congr' ?_
  filter_upwards [hp.eventually (hU.mem_nhds hn), self_mem_nhdsWithin] with t htU (ht0 : 0 < t)
  have hIm : 0 < ((v n : ℂ) + I * t).im := by simpa using ht0
  rw [Function.comp_apply, hagree _ htU hIm, jacobiThetaThreeTau, ← ofReal_div]
  simp only [v, ofReal_div, ofReal_intCast, ofReal_natCast]

/-- Extract a sequence of zeros in the upper half-plane approaching the boundary. -/
private theorem exists_thetaZeros_tendsto {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    ∃ τ : ℕ → ℂ, Tendsto τ atTop (𝓝 (x : ℂ)) ∧
      ∀ n, 0 < (τ n).im ∧ jacobiThetaThreeTau z (τ n) = 0 := by
  let k (n : ℕ) : ℤ := if 0 < z.im then (n : ℤ) else -(n : ℤ) - 1
  let b (n : ℕ) : ℝ := (k n : ℝ) + 1 / 2
  let A (n : ℕ) : ℝ := z.re / π - (b n) * x - 1 / 2
  let m (n : ℕ) : ℤ := ⌊A n⌋
  let τ (n : ℕ) : ℂ := (z / π - ((m n : ℂ) + 1 / 2)) / (b n : ℂ)
  have hb (n : ℕ) : |b n| = (n : ℝ) + 1 / 2 := by
    by_cases h : 0 < z.im
    · simp only [b, k, ite_eq_left h, Int.cast_natCast,
        abs_of_pos (by positivity : 0 < (n : ℝ) + 1 / 2)]
    · have he : b n = -((n : ℝ) + 1 / 2) := by
        simp only [b, k, ite_eq_right h, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
        ring
      rw [he, abs_neg, abs_of_pos (by positivity)]
  have hb0 (n : ℕ) : b n ≠ 0 := by
    intro h
    have he := hb n
    rw [h, abs_zero] at he
    exact (by positivity : (n : ℝ) + 1 / 2 ≠ 0) he.symm
  have hbC (n : ℕ) : (b n : ℂ) = (k n : ℂ) + 1 / 2 := by
    dsimp only [b]
    push_cast
    rfl
  have him (n : ℕ) : (τ n).im = (z.im / π) / b n := by
    dsimp only [τ]
    rw [div_ofReal_im, sub_im, div_ofReal_im]
    norm_num
  have hτ (n : ℕ) : 0 < (τ n).im := by
    rw [him]
    dsimp only [b, k]
    by_cases h : 0 < z.im
    · rw [ite_eq_left h]
      exact div_pos (div_pos h Real.pi_pos) (by positivity)
    · rw [ite_eq_right h]
      apply div_pos_of_neg_of_neg
      · exact div_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt h) hz) Real.pi_pos
      · push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨τ, ?_, fun n => ⟨hτ n, ?_⟩⟩
  · have hnum (n : ℕ) : ‖z / π - ((m n : ℂ) + 1 / 2) - (x : ℂ) * (b n : ℂ)‖ ≤
        1 + |z.im / π| := by
      let w := z / π - ((m n : ℂ) + 1 / 2) - (x : ℂ) * (b n : ℂ)
      have hr : w.re = A n - (m n : ℝ) := by
        simp only [w, A, sub_re, add_re, div_ofReal_re, intCast_re, mul_re, ofReal_re,
          ofReal_im, mul_zero, sub_zero]
        norm_num
        ring
      have hi : w.im = z.im / π := by
        simp only [w, sub_im, add_im, div_ofReal_im, intCast_im, mul_im, ofReal_re,
          ofReal_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
        norm_num
      have h₁ : (m n : ℝ) ≤ A n := Int.floor_le _
      have h₂ : A n < (m n : ℝ) + 1 := Int.lt_floor_add_one _
      refine (norm_le_abs_re_add_abs_im w).trans ?_
      rw [hr, hi, abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith
    have hbound (n : ℕ) : ‖τ n - (x : ℂ)‖ ≤ (1 + |z.im / π|) / ((n : ℝ) + 1 / 2) := by
      have he : τ n - (x : ℂ) =
          (z / π - ((m n : ℂ) + 1 / 2) - (x : ℂ) * (b n : ℂ)) / (b n : ℂ) := by
        dsimp only [τ]
        field_simp [ofReal_ne_zero.mpr (hb0 n)]
      rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, hb]
      exact div_le_div_of_nonneg_right (hnum n) (by positivity)
    have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1 / 2) atTop atTop := by
      refine tendsto_atTop.2 fun u => ?_
      have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      exact ((tendsto_atTop.1 ht) u).mono fun n hn => by linarith
    have h := hN.inv_tendsto_atTop.const_mul (1 + |z.im / π|)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall hbound) ?_
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using h
  · refine (jacobiThetaThreeTau_eq_zero_iff (hτ n) z).mpr ⟨m n, k n, ?_⟩
    dsimp only [τ]
    rw [← hbC n, mul_div_cancel₀ _ (ofReal_ne_zero.mpr (hb0 n))]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring_nf

/-- Accumulate zeros in the nonreal argument case. -/
private theorem frequently_zero_of_theta_nonreal {z : ℂ} (hz : z.im ≠ 0) {x : ℝ}
    {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hx : (x : ℂ) ∈ U)
    (hagree : ∀ τ ∈ U, 0 < τ.im → f τ = jacobiThetaThreeTau z τ) :
    ∃ᶠ τ in 𝓝[≠] (x : ℂ), f τ = 0 := by
  obtain ⟨τ, ht, hτ⟩ := exists_thetaZeros_tendsto hz x
  have ht' : Tendsto τ atTop (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht ?_
    exact Eventually.of_forall fun n => by
      intro h
      have h₀ : (τ n).im = 0 := by rw [h, ofReal_im]
      exact (hτ n).1.ne' h₀
  apply ht'.frequently
  apply Eventually.frequently
  filter_upwards [ht.eventually (hU.mem_nhds hx)] with n hn
  exact (hagree _ hn (hτ n).1).trans (hτ n).2

/-- Choose a cusp height satisfying the required phase condition. -/
private theorem exists_thetaCusp_height (z : ℂ) :
    ∃ d : ℝ, 0 < d ∧ ∃ k : ℤ, z.im = (k : ℝ) * d * π := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · refine ⟨-z.im / π, div_pos (by linarith) Real.pi_pos, -1, ?_⟩
    push_cast
    field_simp [Real.pi_ne_zero]
  · refine ⟨1, one_pos, 0, ?_⟩
    simp [h]
  · refine ⟨z.im / π, div_pos h Real.pi_pos, 1, ?_⟩
    push_cast
    field_simp [Real.pi_ne_zero]

/-- Nonvanishing of the third theta function at the selected height. -/
private theorem thetaThree_ne_zero_at_height {z : ℂ} {d : ℝ} (hd : 0 < d) {k : ℤ}
    (hk : z.im = (k : ℝ) * d * π) (x : ℝ) (n : ℕ) :
    jacobiThetaThreeTau z ((x : ℂ) + I * ((d / ((n : ℝ) + 1) : ℝ) : ℂ)) ≠ 0 := by
  intro h
  let τ : ℂ := (x : ℂ) + I * ((d / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hi : τ.im = d / ((n : ℝ) + 1) := by
    simp only [τ, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul,
      one_mul, zero_add]
  have hτ : 0 < τ.im := by rw [hi]; exact div_pos hd (by positivity)
  obtain ⟨m, j, hj⟩ := (jacobiThetaThreeTau_eq_zero_iff hτ z).mp h
  have hI : z.im = ((j : ℝ) + 1 / 2) * τ.im * π := by
    conv_lhs => rw [hj]
    norm_num [mul_im, mul_re, add_im, add_re, div_im, div_re]
  rw [hi, hk, ← mul_div_assoc, div_mul_eq_mul_div] at hI
  have he := (eq_div_iff (by positivity : ((n : ℝ) + 1) ≠ 0)).mp hI
  have hQ : (j : ℝ) + 1 / 2 = (k : ℝ) * ((n : ℝ) + 1) := by
    apply mul_right_cancel₀ (mul_ne_zero hd.ne' Real.pi_ne_zero)
    linear_combination -he
  let l : ℤ := k * ((n : ℤ) + 1)
  have hZ : 2 * j + 1 = 2 * l := by
    exact_mod_cast (show 2 * (j : ℝ) + 1 = 2 * (l : ℝ) from by
      dsimp only [l]
      push_cast
      linarith)
  omega

/-- DLMF §20.2(ii): `Im τ = 0` is a natural boundary of `θ₃(z|·)`: no real point has a
neighbourhood on which an analytic function agrees with `θ₃(z|τ)` for `Im τ > 0`. -/
@[dlmf 20.2.ii]
theorem jacobiThetaThreeTau_natural_boundary (z : ℂ) (x : ℝ) :
    ¬ ∃ U : Set ℂ, IsOpen U ∧ (x : ℂ) ∈ U ∧ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧
      ∀ τ ∈ U, 0 < τ.im → f τ = jacobiThetaThreeTau z τ := by
  rintro ⟨U, hU, hx, f, hf, hagree⟩
  have hz : ∃ᶠ τ in 𝓝[≠] (x : ℂ), f τ = 0 := by
    by_cases h : z.im = 0
    · have he : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa)
      rw [he] at hagree
      exact frequently_zero_of_theta_real_cusps hU hx hf.continuousOn hagree
    · exact frequently_zero_of_theta_nonreal h hU hx hagree
  have hf0 : ∀ᶠ τ in 𝓝 (x : ℂ), f τ = 0 :=
    (hf.analyticOnNhd hU x hx).frequently_zero_iff_eventually_zero.mp hz
  obtain ⟨d, hd, k, hk⟩ := exists_thetaCusp_height z
  let t (n : ℕ) : ℝ := d / ((n : ℝ) + 1)
  let w (n : ℕ) : ℂ := (x : ℂ) + I * (t n : ℂ)
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact ((tendsto_atTop.1 ht) u).mono fun n hn => by linarith
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [t, div_eq_mul_inv, Pi.inv_apply, mul_zero] using hN.inv_tendsto_atTop.const_mul d
  have hc : ContinuousAt (fun t : ℝ => (x : ℂ) + I * t) 0 := by fun_prop
  have hw : Tendsto w atTop (𝓝 (x : ℂ)) := by
    change Tendsto ((fun u : ℝ => (x : ℂ) + I * u) ∘ t) atTop (𝓝 (x : ℂ))
    simpa only [ofReal_zero, mul_zero, add_zero] using hc.tendsto.comp ht
  obtain ⟨n, hnU, hn0⟩ := ((hw.eventually (hU.mem_nhds hx)).and (hw.eventually hf0)).exists
  have hpos : 0 < (w n).im := by
    have h : 0 < t n := div_pos hd (by positivity)
    simpa only [w, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul,
      one_mul, zero_add] using h
  exact thetaThree_ne_zero_at_height hd hk x n ((hagree _ hnU hpos).symm.trans hn0)

end DLMF.Theta

end
