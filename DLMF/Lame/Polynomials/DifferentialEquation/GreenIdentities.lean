/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.Polynomials.Basic
import DLMF.Lame.Polynomials.DifferentialEquation.PolynomialOperator
import DLMF.Lame.Polynomials.Basis
import DLMF.Elliptic.JacobiIdentities
import DLMF.JacobiElliptic.Derivatives.ThetaWronskians
import DLMF.JacobiElliptic.PeriodsPolesZeros
import DLMF.JacobiElliptic.QuarterPeriodShifts
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.Theta.SeriesAndZeros

/-!
# Regularity, reflections and Green identities for Lamé polynomials

For real modulus `0 < k < 1`, the real axis and the line `K + iℝ` avoid Jacobi poles.
Green identities and reflection signs yield Lamé product orthogonality
(DLMF §29.14).

## Main results

* `isJacobiRegular_ofReal`.
* `isJacobiRegular_K_add_I_mul`.
* `lameInner_lameProduct_eq`.
* `lamePolynomialE_wronskian_eq_zero_of_reflection`.
-/

public noncomputable section

open Polynomial Complex DLMF.JacobiElliptic DLMF.Elliptic Filter Set
open scoped Topology
open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

namespace DLMF.Lame

/-- For real `0 < k < 1`, a point other than `2pK + (2q+1)iK'` is not a pole of `sn, cn, dn`. -/
lemma isJacobiRegular_of_ne_pole {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : ∀ p q : ℤ,
      z ≠ 2 * p * Real.completeEllipticKOfParameter (k ^ 2) + (2 * q + 1) * I *
          Real.completeEllipticKOfParameter (1 - k ^ 2)) :
    IsJacobiRegular .n z k := by
  have hkD : (k : ℂ) ∈ jacobiModulusDomain := ofReal_mem_jacobiModulusDomain hk0 hk1
  have hτ := jacobiTau_im_pos hkD
  have hK : completeEllipticK (k : ℂ) = (Real.completeEllipticKOfParameter (k ^ 2) : ℂ) :=
    completeEllipticK_ofReal (by nlinarith)
  have hK' : completeEllipticKPrime (k : ℂ) = (Real.completeEllipticKOfParameter (1 - k ^ 2) : ℂ) :=
    completeEllipticKPrime_ofReal (by positivity)
  have hK0 := completeEllipticK_ne_zero hkD
  intro h0
  have h4 : jacobiThetaFourTau (jacobiThetaArgument z k) (jacobiTau k) = 0 := by
    simp only [jacobiLetterTheta, div_eq_zero_iff] at h0
    exact h0.resolve_right (jacobiThetaFourTau_zero_ne_zero hτ)
  obtain ⟨m, n, hmn⟩ := ((DLMF.Theta.jacobiThetaTau_eq_zero_iff hτ _).2.2.2).1 h4
  apply hz m n
  rw [jacobiThetaArgument, jacobiTau, hK', hK] at hmn
  rw [hK] at hK0
  field_simp at hmn
  linear_combination hmn

/-- Real points are regular. -/
theorem isJacobiRegular_ofReal {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : ℝ) :
    IsJacobiRegular .n (x : ℂ) k := by
  refine isJacobiRegular_of_ne_pole hk0 hk1 fun p q h => ?_
  have hK' : 0 < Real.completeEllipticKOfParameter (1 - k ^ 2) :=
      Real.completeEllipticKOfParameter_pos (by nlinarith)
  have := congrArg Complex.im h
  simp at this
  have hq : (2 * (q : ℝ) + 1) ≠ 0 := by
    intro h2
    have : (2 * q + 1 : ℤ) = 0 := by exact_mod_cast h2
    omega
  rcases this with h1 | h1
  · exact hq (by linarith)
  · linarith

/-- The points `K + iτ`, `τ` real, are regular. -/
theorem isJacobiRegular_K_add_I_mul {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (τ : ℝ) :
    IsJacobiRegular .n ((Real.completeEllipticKOfParameter (k ^ 2) : ℂ) + I * τ) k := by
  refine isJacobiRegular_of_ne_pole hk0 hk1 fun p q h => ?_
  have hK : 0 < Real.completeEllipticKOfParameter (k ^ 2) :=
      Real.completeEllipticKOfParameter_pos (by nlinarith)
  have hK' : 0 < Real.completeEllipticKOfParameter (1 - k ^ 2) :=
      Real.completeEllipticKOfParameter_pos (by nlinarith)
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  have hp : (1 : ℝ) = 2 * p := by
    have := mul_right_cancel₀ hK.ne' (show 1 * Real.completeEllipticKOfParameter (k ^ 2) =
      (2 * p) * Real.completeEllipticKOfParameter (k ^ 2) by linarith)
    exact this
  have : (1 : ℤ) = 2 * p := by exact_mod_cast hp
  omega

/-- Green's identity for two solutions of Lamé's equation along the segment `x ↦ p₀ + u x`. -/
private lemma integral_lame_green {k : ℂ} (hk : k ∈ jacobiModulusDomain) {h1 h2 ν1 ν2 : ℂ}
    {E1 E2 : ℂ → ℂ}
    (hE1 : IsLameSolutionOn h1 ν1 k E1 {z | IsJacobiRegular .n z k})
    (hE2 : IsLameSolutionOn h2 ν2 k E2 {z | IsJacobiRegular .n z k}) (p0 u : ℂ) (a b : ℝ)
    (hreg : ∀ x : ℝ, IsJacobiRegular .n (p0 + u * x) k) :
    ∫ x in a..b, u * ((h2 - h1) - (ν2 * (ν2 + 1) - ν1 * (ν1 + 1)) * k ^ 2 *
        jacobiSn (p0 + u * x) k ^ 2) * E1 (p0 + u * x) * E2 (p0 + u * x) =
      (deriv E1 (p0 + u * b) * E2 (p0 + u * b) - E1 (p0 + u * b) * deriv E2 (p0 + u * b)) -
      (deriv E1 (p0 + u * a) * E2 (p0 + u * a) - E1 (p0 + u * a) * deriv E2 (p0 + u * a)) := by
  set γ : ℝ → ℂ := fun x => p0 + u * x with hγdef
  have hγ : ∀ x : ℝ, HasDerivAt γ u x := fun x => by
    have := ((hasDerivAt_id x).ofReal_comp.const_mul u).const_add p0
    simpa [hγdef] using this
  have hγc : Continuous γ := by rw [hγdef]; fun_prop
  have hD : ∀ x : ℝ, HasDerivAt (fun x => deriv E1 (γ x) * E2 (γ x) - E1 (γ x) * deriv E2 (γ x))
      (u * ((h2 - h1) - (ν2 * (ν2 + 1) - ν1 * (ν1 + 1)) * k ^ 2 * jacobiSn (γ x) k ^ 2) *
        E1 (γ x) * E2 (γ x)) x := fun x => by
    have r := hreg x
    have d1 := (hE1.hasDerivAt_deriv _ r).comp x (hγ x)
    have d2 := (hE2.hasDerivAt_deriv _ r).comp x (hγ x)
    have e1 := (hE1.differentiableAt _ r).hasDerivAt.comp x (hγ x)
    have e2 := (hE2.differentiableAt _ r).hasDerivAt.comp x (hγ x)
    convert (d1.mul e2).sub (e1.mul d2) using 1
    · rfl
    · simp only [Function.comp_apply, hγdef]; ring
  have hcont : Continuous fun x => u * ((h2 - h1) - (ν2 * (ν2 + 1) - ν1 * (ν1 + 1)) * k ^ 2 *
      jacobiSn (γ x) k ^ 2) * E1 (γ x) * E2 (γ x) := by
    have hs : Continuous fun x => jacobiSn (γ x) k := continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_jacobiSn hk (hreg x)).continuousAt.comp (f := γ) hγc.continuousAt
    have c1 : Continuous fun x => E1 (γ x) := continuous_iff_continuousAt.2 fun x =>
      (hE1.differentiableAt _ (hreg x)).continuousAt.comp (f := γ) hγc.continuousAt
    have c2 : Continuous fun x => E2 (γ x) := continuous_iff_continuousAt.2 fun x =>
      (hE2.differentiableAt _ (hreg x)).continuousAt.comp (f := γ) hγc.continuousAt
    exact ((continuous_const.mul (continuous_const.sub (continuous_const.mul (hs.pow 2)))).mul
      c1).mul c2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    (hcont.intervalIntegrable _ _)

/-- The Wronskian of two functions with the same reflection symmetry about `p` vanishes at
`p`. -/
private lemma wronskian_eq_zero_of_reflection {E1 E2 : ℂ → ℂ} {p σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (h1 : ∀ z, E1 (p - z) = σ * E1 (p + z)) (h2 : ∀ z, E2 (p - z) = σ * E2 (p + z))
    (hd1 : DifferentiableAt ℂ E1 p) (hd2 : DifferentiableAt ℂ E2 p) :
    deriv E1 p * E2 p - E1 p * deriv E2 p = 0 := by
  rcases hσ with rfl | rfl
  · have hz : ∀ {E : ℂ → ℂ}, DifferentiableAt ℂ E p → (∀ z, E (p - z) = 1 * E (p + z)) →
        deriv E p = 0 := fun {E} hd hE => by
      have a1 : HasDerivAt (fun z => E (p + z)) (deriv E p) 0 :=
        HasDerivAt.comp_const_add p 0 (by simpa using hd.hasDerivAt)
      have a2 : HasDerivAt (fun z => E (p - z)) (-deriv E p) 0 :=
        HasDerivAt.comp_const_sub p 0 (by simpa using hd.hasDerivAt)
      have e : (fun z => E (p - z)) = fun z => E (p + z) := funext fun z => by simp [hE z]
      rw [e] at a2
      have := a1.unique a2
      linear_combination this / 2
    rw [hz hd1 h1, hz hd2 h2]; ring
  · have hz : ∀ {E : ℂ → ℂ}, (∀ z, E (p - z) = -1 * E (p + z)) → E p = 0 := fun {E} hE => by
      have := hE 0
      simp only [sub_zero, add_zero] at this
      linear_combination this / 2
    rw [hz h1, hz h2]; ring

/-- Green's identity, split. -/
private lemma integral_lame_green_split {k : ℂ} (hk : k ∈ jacobiModulusDomain) {h1 h2 ν1 ν2 : ℂ}
    {E1 E2 : ℂ → ℂ}
    (hE1 : IsLameSolutionOn h1 ν1 k E1 {z | IsJacobiRegular .n z k})
    (hE2 : IsLameSolutionOn h2 ν2 k E2 {z | IsJacobiRegular .n z k}) (p0 u : ℂ) (a b : ℝ)
    (hreg : ∀ x : ℝ, IsJacobiRegular .n (p0 + u * x) k) :
    u * ((h2 - h1) * ∫ x in a..b, E1 (p0 + u * x) * E2 (p0 + u * x)) -
      u * ((ν2 * (ν2 + 1) - ν1 * (ν1 + 1)) * k ^ 2 *
        ∫ x in a..b, jacobiSn (p0 + u * x) k ^ 2 * (E1 (p0 + u * x) * E2 (p0 + u * x))) =
      (deriv E1 (p0 + u * b) * E2 (p0 + u * b) - E1 (p0 + u * b) * deriv E2 (p0 + u * b)) -
      (deriv E1 (p0 + u * a) * E2 (p0 + u * a) - E1 (p0 + u * a) * deriv E2 (p0 + u * a)) := by
  rw [← integral_lame_green hk hE1 hE2 p0 u a b hreg]
  have hγc : Continuous fun x : ℝ => p0 + u * x := by fun_prop
  have hs : Continuous fun x : ℝ => jacobiSn (p0 + u * x) k :=
    continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_jacobiSn hk (hreg x)).continuousAt.comp (f := fun x : ℝ => p0 + u * x)
        hγc.continuousAt
  have c1 : Continuous fun x : ℝ => E1 (p0 + u * x) := continuous_iff_continuousAt.2 fun x =>
    (hE1.differentiableAt _ (hreg x)).continuousAt.comp (f := fun x : ℝ => p0 + u * x)
      hγc.continuousAt
  have c2 : Continuous fun x : ℝ => E2 (p0 + u * x) := continuous_iff_continuousAt.2 fun x =>
    (hE2.differentiableAt _ (hreg x)).continuousAt.comp (f := fun x : ℝ => p0 + u * x)
      hγc.continuousAt
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub]
  · exact intervalIntegral.integral_congr fun x _ => by ring
  · exact (continuous_const.mul (continuous_const.mul (c1.mul c2))).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_const.mul
      ((hs.pow 2).mul (c1.mul c2)))).intervalIntegrable _ _

/-- `H_m < H_{m'}` for `m < m' ≤ n` (29.15.3). -/
theorem lamePolynomialH_lt_of_lt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType) {n m m' : ℕ}
    (h : m < m') (hm' : m' ≤ n) : lamePolynomialH t n m k < lamePolynomialH t n m' k := by
  have hs := (lamePolynomialH_strictMono hk0 hk1 t n).2.2
  induction m', h using Nat.le_induction with
  | base => exact hs m (by omega)
  | succ j hj ih => exact (ih (by omega)).trans (hs j (by omega))

/-- Continuity along a line of a solution of Lamé's equation and of `sn`. -/
private lemma continuous_comp_line_of_isLameSolutionOn {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    {h ν : ℂ} {E : ℂ → ℂ}
    (hE : IsLameSolutionOn h ν k E {z | IsJacobiRegular .n z k}) (p0 u : ℂ)
    (hreg : ∀ x : ℝ, IsJacobiRegular .n (p0 + u * x) k) :
    Continuous (fun x : ℝ => E (p0 + u * x)) ∧
      Continuous (fun x : ℝ => jacobiSn (p0 + u * x) k) := by
  have hγc : Continuous fun x : ℝ => p0 + u * x := by fun_prop
  exact ⟨continuous_iff_continuousAt.2 fun x =>
    (hE.differentiableAt _ (hreg x)).continuousAt.comp (f := fun x : ℝ => p0 + u * x)
      hγc.continuousAt, continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_jacobiSn hk (hreg x)).continuousAt.comp (f := fun x : ℝ => p0 + u * x)
      hγc.continuousAt⟩

/-- The integral over a period of a periodic function odd about `c` vanishes. -/
private lemma intervalIntegral_eq_zero_of_periodic_of_odd (f : ℝ → ℂ) (T c : ℝ)
    (hper : ∀ x, f (x + T) = f x)
    (hodd : ∀ x, f (c - x) = -f (c + x)) : ∫ x in (0 : ℝ)..T, f x = 0 := by
  have h1 : ∫ x in (0 : ℝ)..T, f x = ∫ x in (c - T / 2)..(c - T / 2 + T), f x := by
    simpa using (Function.Periodic.intervalIntegral_add_eq (f := f) hper 0 (c - T / 2))
  have h2 : ∫ x in (c - T / 2)..(c - T / 2 + T), f x = ∫ y in (-(T / 2))..(T / 2), f (c + y) := by
    rw [intervalIntegral.integral_comp_add_left]; congr 1; ring
  have h3 : ∫ y in (-(T / 2))..(T / 2), f (c + -y) = ∫ y in (-(T / 2))..(T / 2), f (c + y) := by
    rw [intervalIntegral.integral_comp_neg (fun y => f (c + y))]; simp
  have h4 : ∫ y in (-(T / 2))..(T / 2), f (c + -y) = -∫ y in (-(T / 2))..(T / 2), f (c + y) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ => by
      simp only [← sub_eq_add_neg]; exact hodd y
  rw [h1, h2]
  linear_combination (h3.symm.trans h4) / 2

/-- The inner product 29.14.2 of two products `E(s)E(K + iτ)` on `[0, a] × [0, b]` in terms of
one-dimensional integrals. -/
theorem lameInner_lameProduct_eq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {t t' : LamePolynomialType}
    {n m n' m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n') (a b : ℝ) :
    lameInner k a b (lameProduct t n m k) (lameProduct t' n' m' k) =
      (∫ x in (0 : ℝ)..a, lamePolynomialE t n m x k * lamePolynomialE t' n' m' x k) *
        (∫ x in (0 : ℝ)..b, jacobiSn (Real.completeEllipticKOfParameter (k ^ 2) + I * x) k ^ 2 *
          (lamePolynomialE t n m (Real.completeEllipticKOfParameter (k ^ 2) + I * x) k *
            lamePolynomialE t' n' m' (Real.completeEllipticKOfParameter (k ^ 2) + I * x) k)) -
      (∫ x in (0 : ℝ)..a, jacobiSn x k ^ 2 *
          (lamePolynomialE t n m x k * lamePolynomialE t' n' m' x k)) *
        (∫ x in (0 : ℝ)..b, lamePolynomialE t n m
            (Real.completeEllipticKOfParameter (k ^ 2) + I * x) k *
            lamePolynomialE t' n' m' (Real.completeEllipticKOfParameter (k ^ 2) + I * x) k) := by
  set K := Real.completeEllipticKOfParameter (k ^ 2)
  have hk := ofReal_mem_jacobiModulusDomain hk0 hk1
  have S1 := lamePolynomialE_isLameSolutionOn hk0 hk1 t hm
  have S2 := lamePolynomialE_isLameSolutionOn hk0 hk1 t' hm'
  have rr : ∀ x : ℝ, IsJacobiRegular .n (0 + 1 * x) k := fun x => by
    simpa using isJacobiRegular_ofReal hk0 hk1 x
  have rv : ∀ x : ℝ, IsJacobiRegular .n ((K : ℂ) + I * x) k := isJacobiRegular_K_add_I_mul hk0 hk1
  obtain ⟨cf1, cs⟩ := continuous_comp_line_of_isLameSolutionOn hk S1 0 1 rr
  obtain ⟨cf2, -⟩ := continuous_comp_line_of_isLameSolutionOn hk S2 0 1 rr
  obtain ⟨cg1, csv⟩ := continuous_comp_line_of_isLameSolutionOn hk S1 (K : ℂ) I rv
  obtain ⟨cg2, -⟩ := continuous_comp_line_of_isLameSolutionOn hk S2 (K : ℂ) I rv
  simp only [zero_add, one_mul] at cf1 cs cf2
  have hin : ∀ s : ℝ, ∫ τ in (0 : ℝ)..b, lameOrthWeight k s τ * lameProduct t n m k s τ *
      lameProduct t' n' m' k s τ =
      lamePolynomialE t n m s k * lamePolynomialE t' n' m' s k *
        (∫ x in (0 : ℝ)..b, jacobiSn (K + I * x) k ^ 2 *
          (lamePolynomialE t n m (K + I * x) k * lamePolynomialE t' n' m' (K + I * x) k)) -
      jacobiSn s k ^ 2 * (lamePolynomialE t n m s k * lamePolynomialE t' n' m' s k) *
        (∫ x in (0 : ℝ)..b,
          lamePolynomialE t n m (K + I * x) k * lamePolynomialE t' n' m' (K + I * x) k) := by
    intro s
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun τ _ => by
        simp only [lameOrthWeight, lameProduct]; ring
    · exact (continuous_const.mul ((csv.pow 2).mul (cg1.mul cg2))).intervalIntegrable _ _
    · exact (continuous_const.mul (cg1.mul cg2)).intervalIntegrable _ _
  rw [lameInner, intervalIntegral.integral_congr fun s _ => hin s,
    intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  · exact ((cf1.mul cf2).mul continuous_const).intervalIntegrable _ _
  · exact (((cs.pow 2).mul (cf1.mul cf2)).mul continuous_const).intervalIntegrable _ _

/-- Orthogonality from Green's identity: if the Wronskians vanish at the ends of `[0, a]` and of
`K + i[0, b]` and the eigenvalue pairs differ, the inner product vanishes. -/
theorem lameInner_lameProduct_eq_zero_of_wronskian {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    {t t' : LamePolynomialType}
    {n m n' m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n') (a b : ℝ)
    (hW : ∀ z ∈ ({0, (a : ℂ), (Real.completeEllipticKOfParameter (k ^ 2) : ℂ),
        (Real.completeEllipticKOfParameter (k ^ 2) : ℂ) + I * b} : Set ℂ),
      deriv (fun z => lamePolynomialE t n m z k) z * lamePolynomialE t' n' m' z k -
        lamePolynomialE t n m z k * deriv (fun z => lamePolynomialE t' n' m' z k) z = 0)
    (hD : (lamePolynomialH t' n' m' k + t'.order n' * (t'.order n' + 1) * k ^ 2 : ℂ) / 2 -
        (lamePolynomialH t n m k + t.order n * (t.order n + 1) * k ^ 2) / 2 ≠ 0 ∨
      ((t'.order n' : ℂ) * (t'.order n' + 1) - t.order n * (t.order n + 1)) * k ^ 2 ≠ 0) :
    lameInner k a b (lameProduct t n m k) (lameProduct t' n' m' k) = 0 := by
  set K := Real.completeEllipticKOfParameter (k ^ 2) with hKdef
  have hk := ofReal_mem_jacobiModulusDomain hk0 hk1
  have S1 := lamePolynomialE_isLameSolutionOn hk0 hk1 t hm
  have S2 := lamePolynomialE_isLameSolutionOn hk0 hk1 t' hm'
  have rr : ∀ x : ℝ, IsJacobiRegular .n (0 + 1 * x) k := fun x => by
    simpa using isJacobiRegular_ofReal hk0 hk1 x
  have rv : ∀ x : ℝ, IsJacobiRegular .n ((K : ℂ) + I * x) k := isJacobiRegular_K_add_I_mul hk0 hk1
  have G1 := integral_lame_green_split hk S1 S2 0 1 0 a rr
  have G2 := integral_lame_green_split hk S1 S2 (K : ℂ) I 0 b rv
  simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_add, one_mul] at G1 G2
  rw [hW _ (by simp), hW _ (by simp), sub_zero] at G1
  rw [hW _ (by simp), hW _ (by simp), sub_zero] at G2
  rw [lameInner_lameProduct_eq hk0 hk1 hm hm']
  set I0 := ∫ x in (0 : ℝ)..a, lamePolynomialE t n m x k * lamePolynomialE t' n' m' x k
  set I1 := ∫ x in (0 : ℝ)..a, jacobiSn x k ^ 2 *
      (lamePolynomialE t n m x k * lamePolynomialE t' n' m' x k)
  set J0 := ∫ x in (0 : ℝ)..b, lamePolynomialE t n m (K + I * x) k *
      lamePolynomialE t' n' m' (K + I * x) k
  set J1 := ∫ x in (0 : ℝ)..b, jacobiSn (K + I * x) k ^ 2 *
    (lamePolynomialE t n m (K + I * x) k * lamePolynomialE t' n' m' (K + I * x) k)
  set Dh : ℂ := (lamePolynomialH t' n' m' k + t'.order n' * (t'.order n' + 1) * k ^ 2) / 2 -
    (lamePolynomialH t n m k + t.order n * (t.order n + 1) * k ^ 2) / 2
  set Dl : ℂ := ((t'.order n' : ℂ) * (t'.order n' + 1) - t.order n * (t.order n + 1)) * k ^ 2
  have e1 : Dh * I0 = Dl * I1 := by linear_combination G1
  have e2 : Dh * J0 = Dl * J1 := by
    have : I * (Dh * J0 - Dl * J1) = 0 := by linear_combination G2
    linear_combination (mul_eq_zero.mp this).resolve_left I_ne_zero
  rcases hD with hD | hD
  · exact (mul_eq_zero.mp (show Dh * (I0 * J1 - I1 * J0) = 0 by
      linear_combination J1 * e1 - I1 * e2)).resolve_left hD
  · exact (mul_eq_zero.mp (show Dl * (I0 * J1 - I1 * J0) = 0 by
      linear_combination J0 * e1 - I0 * e2)).resolve_left hD

/-- The reflection signs of Table 29.12.1 about `0` (factor `sn`). -/
@[expose]
def lamePolySignSn (t : LamePolynomialType) : ℂ := if t = .sE ∨ t = .scE ∨ t = .sdE ∨ t =
    .scdE then -1 else 1

/-- The defining formula of `lamePolySignSn`. -/
theorem lamePolySignSn_def (t : LamePolynomialType) :
    lamePolySignSn t =
      if t = .sE ∨ t = .scE ∨ t = .sdE ∨ t =
        .scdE then -1 else 1 := rfl

/-- The reflection signs of Table 29.12.1 about `K` (factor `cn`). -/
@[expose]
def lamePolySignCn (t : LamePolynomialType) : ℂ := if t = .cE ∨ t = .scE ∨ t = .cdE ∨ t =
    .scdE then -1 else 1

/-- The defining formula of `lamePolySignCn`. -/
theorem lamePolySignCn_def (t : LamePolynomialType) :
    lamePolySignCn t =
      if t = .cE ∨ t = .scE ∨ t = .cdE ∨ t =
        .scdE then -1 else 1 := rfl

/-- The reflection signs of Table 29.12.1 about `K + iK'` (factor `dn`). -/
@[expose]
def lamePolySignDn (t : LamePolynomialType) : ℂ := if t = .dE ∨ t = .sdE ∨ t = .cdE ∨ t =
    .scdE then -1 else 1

/-- The defining formula of `lamePolySignDn`. -/
theorem lamePolySignDn_def (t : LamePolynomialType) :
    lamePolySignDn t =
      if t = .dE ∨ t = .sdE ∨ t = .cdE ∨ t =
        .scdE then -1 else 1 := rfl

/-- The reflection signs are `±1`. -/
theorem lamePolySign_eq_one_or_neg_one (t : LamePolynomialType) :
    (lamePolySignSn t = 1 ∨ lamePolySignSn t = -1) ∧
        (lamePolySignCn t = 1 ∨ lamePolySignCn t = -1) ∧
      (lamePolySignDn t = 1 ∨ lamePolySignDn t = -1) := by
  cases t <;> simp [lamePolySignSn, lamePolySignCn, lamePolySignDn]

/-- Reflection symmetries and periods of a Lamé polynomial used for the boundary terms. -/
theorem lamePolynomialE_reflection_period {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType) (n m : ℕ) :
    let K : ℂ := Real.completeEllipticKOfParameter (k ^ 2)
    let K' : ℂ := Real.completeEllipticKOfParameter (1 - k ^ 2)
    let E := fun z => lamePolynomialE t n m z k
    (∀ z, E (0 - z) = lamePolySignSn t * E (0 + z)) ∧
        (∀ z, E (K - z) = lamePolySignCn t * E (K + z)) ∧
      (∀ z, E (K + I * K' - z) = lamePolySignDn t * E (K + I * K' + z)) ∧
      (∀ z, E (z + 4 * K) = E z) ∧ (∀ z, E (4 * K - z) = lamePolySignSn t * E (4 * K + z)) ∧
      (∀ z, E (K + I * (2 * K') - z) = lamePolySignCn t * E (K + I * (2 * K') + z)) := by
  intro K K' E
  have par := lamePolynomialE_parities hk0 hk1 t n m
  have per := lamePolynomialE_periods hk0 hk1 t n m
  have h2i : ∀ w, E (w + I * (2 * K')) = lamePolySignCn t * lamePolySignDn t * E w := fun w => by
    have := lamePolynomialE_of_jacobi_scale t n m (z' := w + 2 * I * K') (z := w) (ε := 1) (a := -1)
      (b := -1) (Or.inl rfl) (by rw [(jacobiSn_cnk_dnk_add_periods hk0 hk1 w).2.1.1]; ring)
      (by rw [(jacobiSn_cnk_dnk_add_periods hk0 hk1 w).2.1.2.1]; ring)
      (by rw [(jacobiSn_cnk_dnk_add_periods hk0 hk1 w).2.1.2.2]; ring)
    simp only [E, show w + I * (2 * K') = w + 2 * I * K' by ring, this, lamePolySignCn,
                                                              lamePolySignDn]
    cases t <;> simp
  have h4 : ∀ z, E (z + 4 * K) = E z := fun z => by
    have h := (per z).1
    by_cases ht : t = .uE ∨ t = .dE ∨ t = .scE
    · have h' := (per (z + 2 * K)).1
      simp only [ht, ite_true] at h h'
      simp only [E]
      rw [show z + 4 * K = z + 2 * K + 2 * K by ring, h', h]
    · simpa [ht] using h
  refine ⟨fun z => by simpa [E, lamePolySignSn] using (par z).1, fun z => (par z).2.1,
    fun z => (par z).2.2, h4, fun z => ?_, fun z => ?_⟩
  · rw [show 4 * K - z = -z + 4 * K by ring, h4, show 4 * K + z = z + 4 * K by ring, h4]
    simpa [E, lamePolySignSn] using (par z).1
  · rw [show K + I * (2 * K') - z = (K - z) + I * (2 * K') by ring, h2i,
      show K + I * (2 * K') + z = (K + z) + I * (2 * K') by ring, h2i]
    have hK : E (K - z) = lamePolySignCn t * E (K + z) := (par z).2.1
    rw [hK]
    ring

/-- The Wronskian of two Lamé polynomials vanishes at a regular point of common reflection
symmetry. -/
theorem lamePolynomialE_wronskian_eq_zero_of_reflection {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    {t t' : LamePolynomialType} {n m n' m' : ℕ}
    (hm : m ≤ n) (hm' : m' ≤ n') {p σ : ℂ} (hreg : IsJacobiRegular .n p k)
    (hσ : σ = 1 ∨ σ = -1)
    (h1 : ∀ z, lamePolynomialE t n m (p - z) k = σ * lamePolynomialE t n m (p + z) k)
    (h2 : ∀ z, lamePolynomialE t' n' m' (p - z) k = σ * lamePolynomialE t' n' m' (p + z) k) :
    deriv (fun z => lamePolynomialE t n m z k) p * lamePolynomialE t' n' m' p k -
      lamePolynomialE t n m p k * deriv (fun z => lamePolynomialE t' n' m' z k) p = 0 :=
  wronskian_eq_zero_of_reflection (E1 := fun z => lamePolynomialE t n m z k)
    (E2 := fun z => lamePolynomialE t' n' m' z k) hσ h1 h2
    ((lamePolynomialE_isLameSolutionOn hk0 hk1 t hm).differentiableAt _ hreg)
    ((lamePolynomialE_isLameSolutionOn hk0 hk1 t' hm').differentiableAt _ hreg)

/-- Types with the same reflection signs about `0` and `K` and equal orders coincide. -/
private lemma lamePolynomialType_eq_of_sign_eq {t t' : LamePolynomialType} {n n' : ℕ}
    (hs : lamePolySignSn t = lamePolySignSn t')
    (hc : lamePolySignCn t = lamePolySignCn t') (hν : t'.order n' = t.order n) : t' =
        t ∧ n' = n := by
  revert hs hc hν
  cases t <;> cases t' <;>
              norm_num [lamePolySignSn, lamePolySignCn, LamePolynomialType.order] <;> omega

/-- The eigenvalue pairs of distinct Lamé polynomials of the same reflection type about `0` and
`K` differ. -/
theorem lamePoly_eigenvalue_ne {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {t t' : LamePolynomialType}
    {n m n' m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n') (hne : (t, n, m) ≠ (t', n', m'))
    (hs : lamePolySignSn t = lamePolySignSn t') (hc : lamePolySignCn t = lamePolySignCn t') :
    (lamePolynomialH t' n' m' k + t'.order n' * (t'.order n' + 1) * k ^ 2 : ℂ) / 2 -
        (lamePolynomialH t n m k + t.order n * (t.order n + 1) * k ^ 2) / 2 ≠ 0 ∨
      ((t'.order n' : ℂ) * (t'.order n' + 1) - t.order n * (t.order n + 1)) * k ^ 2 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk0.ne')
  have hl : (t'.order n' : ℂ) * (t'.order n' + 1) = t.order n * (t.order n + 1) := by
    have := (mul_eq_zero.mp h2).resolve_right hk2
    linear_combination this
  have hl' : t'.order n' * (t'.order n' + 1) = t.order n * (t.order n + 1) := by
    exact_mod_cast hl
  have hν : t'.order n' = t.order n := by
    rcases lt_trichotomy (t'.order n') (t.order n) with h | h | h
    · exfalso; have : t'.order n' * (t'.order n' + 1) < t.order n * (t.order n + 1) :=
        Nat.mul_lt_mul'' h (by omega)
      omega
    · exact h
    · exfalso; have : t.order n * (t.order n + 1) < t'.order n' * (t'.order n' + 1) :=
        Nat.mul_lt_mul'' h (by omega)
      omega
  have htn : t' = t ∧ n' = n := lamePolynomialType_eq_of_sign_eq hs hc hν
  obtain ⟨rfl, rfl⟩ := htn
  have hH : (lamePolynomialH t' n' m' k : ℂ) = lamePolynomialH t' n' m k := by
    linear_combination 2 * h1
  have hH' : lamePolynomialH t' n' m' k = lamePolynomialH t' n' m k := by exact_mod_cast hH
  rcases lt_trichotomy m m' with h | h | h
  · exact (lamePolynomialH_lt_of_lt hk0 hk1 t' h hm').ne' hH'
  · exact hne (by rw [h])
  · exact (lamePolynomialH_lt_of_lt hk0 hk1 t' h hm).ne hH'

/-- The product of two distinct signs `±1` is `-1`. -/
theorem sign_mul_eq_neg_one_of_ne {σ σ' : ℂ} (h : σ = 1 ∨ σ = -1) (h' : σ' = 1 ∨ σ' = -1)
    (hne : σ ≠ σ') :
    σ * σ' = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> first | (exfalso; exact hne rfl) | ring

/-- If the product of two Lamé polynomials is odd about `c ∈ {0, K}` on the real line, its
integrals over `[0, 4K]` against `1` and `sn²` vanish. -/
theorem integral_lamePolynomialE_mul_eq_zero_of_odd {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    {t t' : LamePolynomialType}
    {n m n' m' : ℕ} (c : ℝ) (hc : c = 0 ∨ c = Real.completeEllipticKOfParameter (k ^ 2))
    (hodd : ∀ z : ℂ, lamePolynomialE t n m (c - z) k * lamePolynomialE t' n' m' (c - z) k =
      -(lamePolynomialE t n m (c + z) k * lamePolynomialE t' n' m' (c + z) k)) :
    (∫ x in (0 : ℝ)..4 * Real.completeEllipticKOfParameter (k ^ 2),
        lamePolynomialE t n m x k * lamePolynomialE t' n' m' x k) = 0 ∧
      (∫ x in (0 : ℝ)..4 * Real.completeEllipticKOfParameter (k ^ 2),
        jacobiSn x k ^ 2 * (lamePolynomialE t n m x k * lamePolynomialE t' n' m' x k)) = 0 := by
  set K := Real.completeEllipticKOfParameter (k ^ 2)
  obtain ⟨-, -, -, p1, -, -⟩ := lamePolynomialE_reflection_period hk0 hk1 t n m
  obtain ⟨-, -, -, p2, -, -⟩ := lamePolynomialE_reflection_period hk0 hk1 t' n' m'
  have sh := jacobiSn_cnk_dnk_add_periods hk0 hk1
  have sper : ∀ z : ℂ, jacobiSn (z + 4 * K) k = jacobiSn z k := fun z => by
    rw [show z + 4 * (K : ℂ) = z + 2 * K + 2 * K by ring, (sh _).1.1, (sh _).1.1, neg_neg]
  have ssym : ∀ z : ℂ, jacobiSn ((c : ℂ) - z) k ^ 2 = jacobiSn ((c : ℂ) + z) k ^ 2 := fun z => by
    rcases hc with rfl | rfl
    · simp only [Complex.ofReal_zero, zero_sub, zero_add, (sh z).2.2.1.1, neg_sq]
    · rw [(sh z).2.2.2.1.1]
  constructor
  · refine intervalIntegral_eq_zero_of_periodic_of_odd _ _ c (fun x => ?_) (fun x => ?_)
    · push_cast; exact congrArg₂ (· * ·) (p1 _) (p2 _)
    · push_cast; exact hodd x
  · refine intervalIntegral_eq_zero_of_periodic_of_odd _ _ c (fun x => ?_) (fun x => ?_)
    · push_cast; rw [sper]; exact congrArg _ (congrArg₂ (· * ·) (p1 _) (p2 _))
    · push_cast; rw [ssym, hodd]; ring

end DLMF.Lame
