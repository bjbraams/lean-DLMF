/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.DifferentialOperators
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.GeneralizedEquation
import TauCeti.Analysis.ODE.Complex.System
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.Convex.PathConnected
import DLMFMathlib.Analysis.Complex.SlitDisc
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence

/-!
# Nonresonant Frobenius fundamental systems

The Euler jets of the local power solutions, after removing each column's
power factor, approach a Vandermonde matrix at zero. The first-order system
for the Euler jets gives the full span on the common slit domain. At infinity,
the reciprocal variable carries the same construction to a neighborhood of zero.
-/

public noncomputable section

open Complex Filter Finset Metric Polynomial Set Matrix
open scoped Topology Matrix

namespace DLMF.Hypergeometric

/-- Apply a linear factor of a polynomial in the Euler operator. -/
private theorem thetaPoly_mul_linear_on {D : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {P : ℂ[X]} (hP : P.Monic) (a : ℂ) :
    EqOn (thetaPoly ((X + C a) * P) f)
      (fun z => eulerTheta (thetaPoly P f) z + a * thetaPoly P f z) D := by
  intro z hz
  have hd : ((X + C a) * P).natDegree = P.natDegree + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_add_C_ne_zero a) hP.ne_zero,
      Polynomial.natDegree_X_add_C, add_comm]
  have hD : HasDerivAt (thetaPoly P f)
      (∑ k ∈ range (P.natDegree + 1), P.coeff k * deriv (eulerTheta^[k] f) z) z := by
    unfold thetaPoly
    refine HasDerivAt.fun_sum fun k _ => ?_
    exact ((analyticOnNhd_eulerTheta_iterate hf k) z hz).differentiableAt.hasDerivAt.const_mul _
  have ht : eulerTheta (thetaPoly P f) z =
      ∑ k ∈ range (P.natDegree + 1), P.coeff k * (eulerTheta^[k + 1] f) z := by
    rw [eulerTheta, hD.deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.iterate_succ_apply', eulerTheta]
    ring
  change thetaPoly ((X + C a) * P) f z =
    eulerTheta (thetaPoly P f) z + a * thetaPoly P f z
  rw [ht, thetaPoly, hd]
  simp only [add_mul, coeff_add, coeff_C_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [coeff_X_mul, coeff_X_mul_zero, zero_mul, add_zero, Nat.add_comm]
  · rw [Finset.sum_range_succ, thetaPoly, Finset.mul_sum]
    simp only [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero, zero_mul,
      add_zero, mul_assoc]

/-- Euler derivative of a complex power times a function. -/
private theorem eulerTheta_cpow_mul {f : ℂ → ℂ} {z r : ℂ}
    (hf : AnalyticAt ℂ f z) (hz : z ∈ slitPlane) :
    eulerTheta (fun w => w ^ r * f w) z =
      z ^ r * (r * f z + eulerTheta f z) := by
  have hn := slitPlane_ne_zero hz
  have hp := (hasDerivAt_id z).cpow_const (c := r) hz
  have hd := (hp.mul hf.differentiableAt.hasDerivAt).deriv
  have hd' : deriv (fun w => w ^ r * f w) z =
      r * z ^ (r - 1) * 1 * f z + z ^ r * deriv f z := hd
  rw [eulerTheta, hd', cpow_sub _ _ hn, cpow_one, eulerTheta]
  field_simp [hn]

/-- Shift the Euler operator polynomial across a power factor. -/
private theorem thetaPoly_shift_cpow_on {D : Set ℂ} (hD : IsOpen D) (hS : D ⊆ slitPlane)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (r : ℂ) (a : Multiset ℂ) :
    EqOn (thetaPoly (generalizedThetaA a) (fun z => z ^ r * f z))
      (fun z => z ^ r * thetaPoly (generalizedThetaA (shiftParameters a r)) f z) D := by
  have hfa : AnalyticOnNhd ℂ (fun z => z ^ r * f z) D := fun z hz =>
    (analyticAt_id.cpow analyticAt_const (hS hz)).mul (hf z hz)
  have hc (x : ℂ) (a : Multiset ℂ) :
      generalizedThetaA (x ::ₘ a) = (X + C x) * generalizedThetaA a := by
    simp [generalizedThetaA]
  induction a using Multiset.induction_on with
  | empty => intro z hz; simp [generalizedThetaA, shiftParameters, thetaPoly]
  | cons a A ih =>
    intro z hz
    have hderiv := ih.deriv hD hz
    have hShift : shiftParameters (a ::ₘ A) r = (a + r) ::ₘ shiftParameters A r := by
      simp [shiftParameters]
    change thetaPoly (generalizedThetaA (a ::ₘ A)) (fun w => w ^ r * f w) z =
      z ^ r * thetaPoly (generalizedThetaA (shiftParameters (a ::ₘ A) r)) f z
    rw [hc, hShift, hc, thetaPoly_mul_linear_on hfa (generalizedThetaA_monic A) a hz,
      thetaPoly_mul_linear_on hf (generalizedThetaA_monic _) (a + r) hz]
    have he : eulerTheta (thetaPoly (generalizedThetaA A) (fun z => z ^ r * f z)) z =
        eulerTheta
          (fun z => z ^ r * thetaPoly (generalizedThetaA (shiftParameters A r)) f z) z := by
      simp only [eulerTheta, hderiv]
    dsimp only
    rw [he, eulerTheta_cpow_mul (analyticOnNhd_thetaPoly hf _ z hz) (hS hz),
      ih hz]
    ring

/-- Euler operator shifted by the Frobenius exponent. -/
private def frobeniusShiftTheta (r : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  fun z => r * f z + eulerTheta f z

/-- Iterating the shifted Euler operator preserves analyticity. -/
private theorem analyticOnNhd_iterate_shiftTheta {D : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (r : ℂ) (k : ℕ) : AnalyticOnNhd ℂ
      ((frobeniusShiftTheta r)^[k] f) D := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (analyticOnNhd_const.mul ih).add (analyticOnNhd_id.mul ih.deriv)

/-- Iterated Euler derivatives of a power times a function. -/
private theorem iterate_theta_cpow_on {D : Set ℂ} (hD : IsOpen D) (hS : D ⊆ slitPlane)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (r : ℂ) (k : ℕ) :
    EqOn (eulerTheta^[k] (fun z => z ^ r * f z))
      (fun z => z ^ r * ((frobeniusShiftTheta r)^[k] f) z) D := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro z hz
    have hd := ih.deriv hD hz
    have he : eulerTheta (eulerTheta^[k] (fun z => z ^ r * f z)) z =
        eulerTheta (fun z => z ^ r * ((frobeniusShiftTheta r)^[k] f) z) z := by
      simp only [eulerTheta, hd]
    exact he.trans (eulerTheta_cpow_mul
      (analyticOnNhd_iterate_shiftTheta hf r k z hz) (hS hz))

/-- Evaluate iterates of the shifted Euler operator at zero. -/
private theorem iterate_shiftTheta_apply_zero (r : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    ((frobeniusShiftTheta r)^[k] f) 0 = r ^ k * f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [frobeniusShiftTheta, eulerTheta, zero_mul, add_zero, ih, pow_succ]
    ring

/-- Iterated Euler derivatives respect equality on an open set. -/
private theorem iterate_theta_eqOn {D : Set ℂ} (hD : IsOpen D) {f g : ℂ → ℂ}
    (hfg : EqOn f g D) (k : ℕ) : EqOn (eulerTheta^[k] f) (eulerTheta^[k] g) D := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro z hz
    simp only [eulerTheta, ih.deriv hD hz]

/-- Iterated Euler derivatives distribute over linear combinations. -/
private theorem iterate_theta_linear_combination {ι : Type*} [Fintype ι] {D : Set ℂ}
    (hD : IsOpen D) {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) D)
    (c : ι → ℂ) (k : ℕ) :
    EqOn (eulerTheta^[k] (fun z => ∑ i, c i * f i z))
      (fun z => ∑ i, c i * (eulerTheta^[k] (f i)) z) D := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro z hz
    have hderiv : HasDerivAt (fun w => ∑ i, c i * (eulerTheta^[k] (f i)) w)
        (∑ i, c i * deriv (eulerTheta^[k] (f i)) z) z :=
      HasDerivAt.fun_sum fun i _ =>
        ((analyticOnNhd_eulerTheta_iterate (hf i) k z hz).differentiableAt.hasDerivAt).const_mul _
    simp only [Function.iterate_succ_apply', eulerTheta, ih.deriv hD hz, hderiv.deriv,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Polynomials in the Euler operator preserve linear combinations. -/
private theorem thetaPoly_linear_combination {ι : Type*} [Fintype ι] {D : Set ℂ}
    (hD : IsOpen D) {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) D)
    (c : ι → ℂ) (P : ℂ[X]) {z : ℂ} (hz : z ∈ D) :
    thetaPoly P (fun z => ∑ i, c i * f i z) z = ∑ i, c i * thetaPoly P (f i) z := by
  simp only [thetaPoly, iterate_theta_linear_combination hD hf c _ hz, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Uniqueness for Euler equation solutions with matching initial jets. -/
private theorem theta_solution_eqOn_of_jet_eq {a b : Multiset ℂ} (h : a.card ≤ b.card + 1)
    {D : Set ℂ} (hD : IsOpen D)
    (hDc : IsPreconnected D)
    (hs : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    (hfe : ∀ z ∈ D, GeneralizedODESolution a b f z)
    (hge : ∀ z ∈ D, GeneralizedODESolution a b g z)
    {w : ℂ} (hw : w ∈ D)
    (hfg : ∀ k : Fin (b.card + 1), (eulerTheta^[k.val] f) w = (eulerTheta^[k.val] g) w) :
    EqOn f g D := by
  classical
  let n := b.card + 1
  let P := generalizedThetaA a
  let Q := generalizedThetaB b
  have hp : P.natDegree ≤ n := (generalizedThetaA_natDegree a).symm ▸ h
  have hq : Q.natDegree = n := by
    rw [show Q = generalizedThetaA ((0 : ℂ) ::ₘ b.map (· - 1)) from
      generalizedThetaB_eq_generalizedThetaA b, generalizedThetaA_natDegree]
    simp [n]
  have hQ : Q.coeff n = 1 := by
    rw [← hq, Monic.coeff_natDegree]
    rw [show Q = generalizedThetaA ((0 : ℂ) ::ₘ b.map (· - 1)) from
      generalizedThetaB_eq_generalizedThetaA b]
    exact generalizedThetaA_monic _
  have hP : P.coeff n = 1 ∨ P.coeff n = 0 := by
    rcases lt_or_eq_of_le hp with hlt | he
    · exact Or.inr (coeff_eq_zero_of_natDegree_lt hlt)
    · exact Or.inl (he ▸ (generalizedThetaA_monic a).coeff_natDegree)
  have hden (z : ℂ) (hz : z ∈ D) : z * (1 - z * P.coeff n) ≠ 0 := by
    refine mul_ne_zero (hs z hz).1 ?_
    rcases hP with hP' | hP'
    · simpa only [hP', mul_one] using sub_ne_zero.mpr (hs z hz).2.symm
    · simp [hP']
  let T (u : ℂ → ℂ) (z : ℂ) (i : Fin n) := (eulerTheta^[i.val] u) z
  let M (z : ℂ) (i j : Fin n) :=
    if i.val + 1 < n then
      if j.val = i.val + 1 then z⁻¹ else 0
    else (z * P.coeff j.val - Q.coeff j.val) / (z * (1 - z * P.coeff n))
  have hM (i j : Fin n) : DifferentiableOn ℂ (fun z => M z i j) D := by
    dsimp only [M]
    split_ifs
    · exact differentiableOn_id.inv fun z hz => (hs z hz).1
    · exact differentiableOn_const _
    · have hnum : DifferentiableOn ℂ (fun z : ℂ => z * P.coeff j.val - Q.coeff j.val) D :=
        (differentiableOn_id.mul_const _).sub (differentiableOn_const _)
      have hd : DifferentiableOn ℂ (fun z : ℂ => z * (1 - z * P.coeff n)) D :=
        differentiableOn_id.mul ((differentiableOn_const _).sub (differentiableOn_id.mul_const _))
      exact hnum.div hd hden
  have hT (u : ℂ → ℂ) (ha : AnalyticOnNhd ℂ u D)
      (he : ∀ z ∈ D, GeneralizedODESolution a b u z) (z : ℂ) (hz : z ∈ D) :
      HasDerivAt (T u) ((M z : Matrix (Fin n) (Fin n) ℂ) *ᵥ T u z) z := by
    have hd (j : ℕ) : HasDerivAt (eulerTheta^[j] u) ((eulerTheta^[j + 1] u) z / z) z := by
      rw [Function.iterate_succ_apply', eulerTheta, mul_div_cancel_left₀ _ (hs z hz).1]
      exact (analyticOnNhd_eulerTheta_iterate ha j z hz).differentiableAt.hasDerivAt
    apply hasDerivAt_pi.mpr
    intro i
    have hEq : ((M z : Matrix (Fin n) (Fin n) ℂ) *ᵥ T u z) i =
        (eulerTheta^[i.val + 1] u) z / z := by
      change ∑ j : Fin n, M z i j * T u z j = _
      by_cases hi : i.val + 1 < n
      · simp only [M, hi, ite_true, ite_mul, zero_mul]
        rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
        · simp [T, div_eq_mul_inv, mul_comm]
        · intro j _ hj
          exact ite_eq_right fun hj' => hj (Fin.ext hj')
        · simp
      · have hin : i.val + 1 = n := by omega
        have htop (R : ℂ[X]) (hR : R.natDegree ≤ n) :
            thetaPoly R u z = (∑ j : Fin n, R.coeff j.val * T u z j) +
              R.coeff n * (eulerTheta^[n] u) z := by
          rw [thetaPoly_eq_sum_range hR, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
        have hode := he z hz
        change thetaPoly Q u z = z * thetaPoly P u z at hode
        rw [htop P hp, htop Q hq.le, hQ, one_mul] at hode
        have hsum : (∑ j : Fin n, (z * P.coeff j.val - Q.coeff j.val) * T u z j) =
            (1 - z * P.coeff n) * (eulerTheta^[n] u) z := by
          simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          linear_combination -hode
        simp only [M, hi, ite_false, div_mul_eq_mul_div]
        rw [← Finset.sum_div, hsum, hin]
        have hne := (mul_ne_zero_iff.mp (hden z hz)).2
        field_simp [(hs z hz).1, hne]
    rw [hEq]
    exact hd i.val
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD w hw
  obtain ⟨v, _, _, _, huniq⟩ := TauCeti.exists_analyticOnNhd_ball_hasDerivAt_mulVec
    (fun i j => (hM i j).mono hball) (T f w)
  have heF := huniq (T f) (fun z hz => hT f hf hfe z (hball hz)) rfl
  have heG := huniq (T g) (fun z hz => hT g hg hge z (hball hz))
    (funext fun k => (hfg k).symm)
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hDc hw ?_
  filter_upwards [ball_mem_nhds w hr] with z hz
  exact congrFun ((heF hz).trans (heG hz).symm) (⟨0, Nat.succ_pos _⟩ : Fin n)

/-- Euler derivatives of the normalized factors at zero give a Vandermonde matrix. -/
private theorem exists_thetaJet_det_ne_zero {n : ℕ} {D U : Set ℂ} (hD : IsOpen D)
    (hS : D ⊆ slitPlane) (hcut : D ⊆ U) (hzero : 0 ∈ U)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, (t : ℂ) ∈ D)
    {r : Fin n → ℂ} (hr : Function.Injective r) {G : Fin n → ℂ → ℂ}
    (hG : ∀ i, AnalyticOnNhd ℂ (G i) U) (hG0 : ∀ i, G i 0 = 1) :
    ∃ z ∈ D, ∀ {F : Fin n → ℂ → ℂ}, (∀ i w, F i w = w ^ r i * G i w) →
      Matrix.det (fun k i => (eulerTheta^[k.val] (F i)) z : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := by
  let W (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
    fun k i => ((frobeniusShiftTheta (r i))^[k.val] (G i)) z
  have hW0 : W 0 = (Matrix.vandermonde r)ᵀ := by
    ext k i
    simp [W, iterate_shiftTheta_apply_zero, hG0, Matrix.vandermonde_apply]
  have hdet0 : (W 0).det ≠ 0 := by
    rw [hW0, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hr
  have hWc : ContinuousAt W 0 := continuousAt_pi.mpr fun k =>
    continuousAt_pi.mpr fun i =>
      (analyticOnNhd_iterate_shiftTheta (hG i) (r i) k.val 0 hzero).continuousAt
  have hdc : ContinuousAt (fun z => (W z).det) 0 :=
    ContinuousAt.comp (continuous_id.matrix_det : Continuous
      (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ)).continuousAt hWc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hdc.tendsto.eventually_ne hdet0)
  let t := min (ε / 2) (1 / 2 : ℝ)
  have ht₀ : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht₁ : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
  let z := (t : ℂ)
  have hzD : z ∈ D := hpos t ⟨ht₀, ht₁⟩
  have hzε : dist z (0 : ℂ) < ε := by
    simpa only [z, dist_zero_right, norm_real, Real.norm_of_nonneg ht₀.le] using htε
  refine ⟨z, hzD, ?_⟩
  intro F hF
  have he : (fun k i => (eulerTheta^[k.val] (F i)) z : Matrix (Fin n) (Fin n) ℂ) =
      W z * Matrix.diagonal (fun i => z ^ r i) := by
    ext k i
    change (eulerTheta^[k.val] (F i)) z = (W z * Matrix.diagonal (fun j => z ^ r j)) k i
    rw [Matrix.mul_diagonal, funext (hF i)]
    rw [iterate_theta_cpow_on hD hS ((hG i).mono hcut) (r i) k.val hzD]
    exact mul_comm _ _
  rw [he, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (hball hzε) (Finset.prod_ne_zero_iff.mpr
    fun _ _ => cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hS hzD))))

/-- A nonzero jet determinant yields a fundamental system. -/
private theorem generalizedFundamentalSystem_of_det {n : ℕ} {a b : Multiset ℂ}
    (hn : n = b.card + 1) (h : a.card ≤ b.card + 1) {D : Set ℂ} (hD : IsOpen D)
    (hDc : IsPreconnected D)
    (hs : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1) {F : Fin n → ℂ → ℂ}
    (hF : ∀ i, AnalyticOnNhd ℂ (F i) D ∧ ∀ z ∈ D, GeneralizedODESolution a b (F i) z)
    {w : ℂ} (hw : w ∈ D)
    (hdet : Matrix.det (fun k i => (eulerTheta^[k.val] (F i)) w :
      Matrix (Fin n) (Fin n) ℂ) ≠ 0) :
    GeneralizedFundamentalSystem a b D F := by
  subst n
  let J : Matrix (Fin (b.card + 1)) (Fin (b.card + 1)) ℂ :=
    fun k i => (eulerTheta^[k.val] (F i)) w
  have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet
  have hlin (c : Fin (b.card + 1) → ℂ) (k : Fin (b.card + 1)) :
      (eulerTheta^[k.val] (fun z => ∑ i, c i * F i z)) w = (J *ᵥ c) k := by
    rw [iterate_theta_linear_combination hD (fun i => (hF i).1) c _ hw]
    simp only [Matrix.mulVec, dotProduct, J, mul_comm]
  refine ⟨hF, Fintype.linearIndependent_iff.mpr ?_, ?_⟩
  · intro c hc i
    have hsum : EqOn (fun z => ∑ j, c j * F j z) (0 : ℂ → ℂ) D := by
      intro z hz
      have he := congrFun hc (⟨z, hz⟩ : D)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using he
    have hz (k : ℕ) : (eulerTheta^[k] (0 : ℂ → ℂ)) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        funext z
        change z * deriv (fun _ : ℂ => (0 : ℂ)) z = 0
        simp
    have hJc : J *ᵥ c = 0 := by
      ext k
      rw [← hlin c k,
        iterate_theta_eqOn hD hsum k.val hw, hz k.val]
      rfl
    have he := congrArg (fun y => J⁻¹ *ᵥ y) hJc
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mulVec,
      Matrix.mulVec_zero] at he
    simp [he]
  · intro f hf hfe
    let y : Fin (b.card + 1) → ℂ := fun k => (eulerTheta^[k.val] f) w
    let c := J⁻¹ *ᵥ y
    have hc : J *ᵥ c = y := by
      rw [show c = J⁻¹ *ᵥ y from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hJ, Matrix.one_mulVec]
    let g : ℂ → ℂ := fun z => ∑ i, c i * F i z
    have hg : AnalyticOnNhd ℂ g D := Finset.analyticOnNhd_fun_sum _ fun i _ =>
      analyticOnNhd_const.mul (hF i).1
    have hge (z : ℂ) (hz : z ∈ D) : GeneralizedODESolution a b g z := by
      unfold GeneralizedODESolution
      dsimp only [g]
      rw [thetaPoly_linear_combination hD (fun i => (hF i).1) c _ hz,
        thetaPoly_linear_combination hD (fun i => (hF i).1) c _ hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [(hF i).2 z hz]; ring
    have hfg (k : Fin (b.card + 1)) :
        (eulerTheta^[k.val] f) w = (eulerTheta^[k.val] g) w :=
      (congrFun hc k).symm.trans (hlin c k).symm
    exact ⟨c, fun z hz => theta_solution_eqOn_of_jet_eq h hD hDc hs hf hg hfe hge hw hfg hz⟩

/-- Embed real points into the Frobenius domain. -/
private theorem ofReal_mem_frobeniusDomain {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ generalizedFrobeniusDomain := by
  refine ⟨Or.inl (by simpa using ht.1), Or.inl ?_⟩
  simpa only [sub_re, one_re, ofReal_re, sub_pos] using ht.2

/-- Preconnectedness of the Frobenius domain. -/
private theorem isPreconnected_frobeniusDomain : IsPreconnected generalizedFrobeniusDomain := by
  let c : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hc : c ∈ generalizedFrobeniusDomain := ofReal_mem_frobeniusDomain (by norm_num)
  have hstar : StarConvex ℝ c generalizedFrobeniusDomain := by
    intro z hz a b ha hb hab
    rcases eq_or_lt_of_le hb with rfl | hb'
    · have ha₁ : a = 1 := by linarith
      simpa [ha₁] using hc
    let w := a • c + b • z
    have him : w.im = b * z.im := by simp [w, c]
    have hre : w.re = a * (1 / 2) + b * z.re := by simp [w, c]
    by_cases hzI : z.im = 0
    · have hz₀ : 0 < z.re := hz.1.resolve_right (fun he => he hzI)
      have hz₁ : z.re < 1 := by
        have h := hz.2.resolve_right (by simp [hzI])
        simpa only [sub_re, one_re, sub_pos] using h
      have hw₀ : 0 < w.re := by
        rw [hre]
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha (by norm_num)) (mul_pos hb' hz₀)
      have hw₁ : w.re < 1 := by
        have h := add_pos_of_nonneg_of_pos
          (mul_nonneg ha (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2))
          (mul_pos hb' (sub_pos.mpr hz₁))
        nlinarith
      exact ⟨Or.inl hw₀, Or.inl (by simpa only [sub_re, one_re, sub_pos] using hw₁)⟩
    · have hwI : w.im ≠ 0 := by rw [him]; exact mul_ne_zero hb'.ne' hzI
      refine ⟨Or.inr hwI, Or.inr ?_⟩
      change (1 - w).im ≠ 0
      simpa only [sub_im, one_im, zero_sub, neg_ne_zero] using hwI
  exact (IsPathConnected.isConnected (hstar.isPathConnected hc)).isPreconnected

/-- Membership in the multiset of a finite parameter family. -/
private theorem mem_parametersOfFin {p : ℕ} (a : Fin p → ℂ) (i : Fin p) :
    a i ∈ parametersOfFin a := by
  simp [parametersOfFin]

/-- Analyticity of the ordinary hypergeometric function on the cut plane. -/
private theorem ordinary_analyticOnNhd_cutPlane {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) : AnalyticOnNhd ℂ (generalizedHypergeometric a b) cutPlane := by
  by_cases hb : a.card = b.card + 1
  · exact analyticOnNhd_const.mul (analyticOnNhd_regularizedGeneralizedHypergeometric hb)
  · exact (analyticOnNhd_generalizedHypergeometric (by omega)).mono (subset_univ _)

/-- Value of the ordinary hypergeometric function at zero. -/
private theorem ordinary_apply_zero {a b : Multiset ℂ} (h : a.card ≤ b.card + 1)
    (hb : LowerParametersRegular b) : generalizedHypergeometric a b 0 = 1 := by
  rw [← (hasSum_generalizedHypergeometric_of_norm_lt_one h hb (z := 0) (by simp)).tsum_eq,
    tsum_eq_single 0]
  · simp [generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero]
  · intro j hj
    simp [zero_pow hj]

/-- Shift the lower parameter polynomial in the Euler operator. -/
private theorem thetaPolynomial_lower_shift {b : Multiset ℂ} {β : ℂ} (hβ : β ∈ b) :
    shiftParameters ((0 : ℂ) ::ₘ b.map (· - 1)) (1 - β) =
      (0 : ℂ) ::ₘ (((2 - β) ::ₘ shiftParameters (b.erase β) (1 - β)).map (· - 1)) := by
  classical
  have he : b.map (· - 1) = (β - 1) ::ₘ (b.erase β).map (· - 1) := by
    simpa only [Multiset.map_cons] using
      congrArg (fun m : Multiset ℂ => m.map (· - 1)) (Multiset.cons_erase hβ).symm
  rw [he]
  simp only [shiftParameters, Multiset.map_cons, Multiset.map_map, zero_add]
  rw [show β - 1 + (1 - β) = 0 by ring, show 2 - β - 1 = 1 - β by ring,
    Multiset.cons_swap (1 - β) 0]
  congr 2
  exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp_apply]; ring

/-- The full nonresonant fundamental system at zero. -/
@[dlmf 16.8.E6]
theorem generalizedFrobeniusZero_fundamental {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (hpq : p ≤ q
    + 1)
    (hb : ∀ j, ∀ n : ℤ, b j ≠ n)
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, b i - b j ≠ n) :
    GeneralizedFundamentalSystem (parametersOfFin a) (parametersOfFin b) generalizedFrobeniusDomain
        (generalizedFrobeniusZero a b) := by
  classical
  let A₀ := parametersOfFin a
  let B₀ := parametersOfFin b
  let D := generalizedFrobeniusDomain
  let R := generalizedFrobeniusRoot b
  let A (i : Fin (q + 1)) := shiftParameters A₀ (R i)
  let B (i : Fin (q + 1)) : Multiset ℂ :=
    Fin.cases (motive := fun _ => Multiset ℂ) B₀
      (fun j => (2 - b j) ::ₘ shiftParameters (B₀.erase (b j)) (1 - b j)) i
  let G (i : Fin (q + 1)) := generalizedHypergeometric (A i) (B i)
  let F := generalizedFrobeniusZero a b
  have hD : IsOpen D := isOpen_slitPlane.inter isOpen_cutPlane
  have hS : D ⊆ slitPlane := inter_subset_left
  have hcut : D ⊆ cutPlane := inter_subset_right
  have haCard : A₀.card = p := by simp [A₀, parametersOfFin]
  have hbCard : B₀.card = q := by simp [B₀, parametersOfFin]
  have hbinj : Function.Injective b := by
    intro i j h
    by_contra hij
    exact hdiff i j hij 0 (by simp [h])
  have hr : Function.Injective R := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exfalso
      apply hb _ 1
      simp only [R, generalizedFrobeniusRoot, Fin.cases_zero, Fin.cases_succ] at h
      push_cast
      linear_combination h
    · exfalso
      apply hb _ 1
      simp only [R, generalizedFrobeniusRoot, Fin.cases_zero, Fin.cases_succ] at h
      push_cast
      linear_combination -h
    · apply congrArg Fin.succ
      apply hbinj
      simp only [R, generalizedFrobeniusRoot, Fin.cases_succ] at h
      linear_combination -h
  have hmem {z : ℂ} (hz : z ∈ B₀) : ∃ j, b j = z := by
    simpa [B₀, parametersOfFin, List.mem_ofFn] using hz
  have hbNodup : B₀.Nodup := by
    simpa [B₀, parametersOfFin] using List.nodup_ofFn_ofInjective hbinj
  have hB (i : Fin (q + 1)) : LowerParametersRegular (B i) := by
    cases i using Fin.cases with
    | zero =>
      intro z hz n he
      obtain ⟨j, rfl⟩ := hmem hz
      exact hb j (-(n : ℤ)) (by simpa only [Int.cast_neg, Int.cast_natCast] using he)
    | succ j =>
      intro z hz n he
      change z ∈ (2 - b j) ::ₘ shiftParameters (B₀.erase (b j)) (1 - b j) at hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · apply hb j ((n : ℤ) + 2)
        push_cast
        linear_combination -he
      · obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hz
        obtain ⟨hune, huB⟩ := hbNodup.mem_erase_iff.mp hu
        obtain ⟨k, rfl⟩ := hmem huB
        apply hdiff k j (by intro h; exact hune (congrArg b h)) (-((n : ℤ) + 1))
        push_cast
        linear_combination he
  have hcount (i : Fin (q + 1)) : (A i).card ≤ (B i).card + 1 := by
    have hAc : (A i).card = p := by simp [A, shiftParameters, haCard]
    have hBc : (B i).card = q := by
      cases i using Fin.cases with
      | zero => exact hbCard
      | succ j =>
        change ((2 - b j) ::ₘ shiftParameters (B₀.erase (b j)) (1 - b j)).card = q
        rw [Multiset.card_cons, shiftParameters, Multiset.card_map,
          Multiset.card_erase_of_mem (mem_parametersOfFin b j), hbCard]
        exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt))
    simpa only [hAc, hBc] using hpq
  have hG (i : Fin (q + 1)) : AnalyticOnNhd ℂ (G i) cutPlane :=
    ordinary_analyticOnNhd_cutPlane (hcount i)
  have hG0 (i : Fin (q + 1)) : G i 0 = 1 := ordinary_apply_zero (hcount i) (hB i)
  have hFG (i : Fin (q + 1)) (z : ℂ) : F i z = z ^ R i * G i z := by
    cases i using Fin.cases with
    | zero =>
      simp [F, G, A, B, A₀, B₀, R, generalizedFrobeniusZero, generalizedFrobeniusRoot,
        shiftParameters, cpow_zero]
    | succ j => simp [F, G, A, B, A₀, B₀, R, generalizedFrobeniusZero, generalizedFrobeniusRoot]
  have hBshift (i : Fin (q + 1)) :
      shiftParameters ((0 : ℂ) ::ₘ B₀.map (· - 1)) (R i) =
        (0 : ℂ) ::ₘ (B i).map (· - 1) := by
    cases i using Fin.cases with
    | zero => simp [R, generalizedFrobeniusRoot, B, shiftParameters]
    | succ j => exact thetaPolynomial_lower_shift (mem_parametersOfFin b j)
  have hFa (i : Fin (q + 1)) : AnalyticOnNhd ℂ (F i) D := by
    rw [funext (hFG i)]
    exact fun z hz => (analyticAt_id.cpow analyticAt_const (hS hz)).mul (hG i z (hcut hz))
  have hFe (i : Fin (q + 1)) (z : ℂ) (hz : z ∈ D) :
      GeneralizedODESolution A₀ B₀ (F i) z := by
    have hg : GeneralizedODESolution (A i) (B i) (G i) z :=
      generalizedHypergeometric_theta_ode' _ _ (Or.inl (hcount i)) (by
        unfold generalizedAnalyticDomain
        split_ifs
        · exact mem_univ _
        · exact hcut hz)
    unfold GeneralizedODESolution at hg ⊢
    rw [funext (hFG i), generalizedThetaB_eq_generalizedThetaA,
      thetaPoly_shift_cpow_on hD hS ((hG i).mono hcut) (R i) _ hz, hBshift,
      ← generalizedThetaB_eq_generalizedThetaA,
      thetaPoly_shift_cpow_on hD hS ((hG i).mono hcut) (R i) A₀ hz,
      ← show A i = shiftParameters A₀ (R i) from rfl]
    dsimp only
    rw [hg]
    ring
  obtain ⟨z, hz, hdet⟩ := exists_thetaJet_det_ne_zero hD hS hcut zero_mem_cutPlane
    (fun _ ht => ofReal_mem_frobeniusDomain ht) hr hG hG0
  have hcard : A₀.card ≤ B₀.card + 1 := by simpa only [haCard, hbCard] using hpq
  exact generalizedFundamentalSystem_of_det (n := q + 1) (by rw [hbCard]) hcard
    hD isPreconnected_frobeniusDomain
      (fun z hz => ⟨slitPlane_ne_zero (hS hz), fun he => (one_sub_ne_zero_of_mem_cutPlane
        (hcut hz)) (he ▸ sub_self _)⟩)
    (fun i => ⟨hFa i, hFe i⟩) hz (hdet hFG)


namespace FrobeniusInfinity

/-- Negative reciprocal coordinate at infinity. -/
private def reciprocal (z : ℂ) : ℂ := -z⁻¹

/-- Unit disk intersected with the slit plane. -/
private def innerDomain : Set ℂ := slitPlane ∩ Metric.ball 0 1

/-- Exterior of the unit disk with the positive real cut removed. -/
private def exteriorDomain : Set ℂ := {z : ℂ | 1 < ‖z‖ ∧ -z ∈ slitPlane}

/-- The inner slit disk is open. -/
private theorem isOpen_innerDomain : IsOpen innerDomain := isOpen_slitPlane.inter isOpen_ball

/-- The exterior slit domain is open. -/
private theorem isOpen_exteriorDomain : IsOpen exteriorDomain :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_slitPlane.preimage continuous_neg)

/-- Analyticity of the negative reciprocal off zero. -/
private theorem analyticAt_reciprocal {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ reciprocal z :=
  (analyticAt_id.inv hz).neg

/-- The reciprocal chart maps the exterior into the inner disk. -/
private theorem reciprocal_mem_innerDomain {z : ℂ} (hz : z ∈ exteriorDomain) :
    reciprocal z ∈ innerDomain := by
  refine ⟨?_, ?_⟩
  · simpa only [reciprocal, inv_neg] using inv_mem_slitPlane hz.2
  · rw [Metric.mem_ball, dist_zero_right, reciprocal, norm_neg, norm_inv]
    exact inv_lt_one_of_one_lt₀ hz.1

/-- The reciprocal chart maps the inner disk into the exterior. -/
private theorem reciprocal_mem_exteriorDomain {z : ℂ} (hz : z ∈ innerDomain) :
    reciprocal z ∈ exteriorDomain := by
  have h := Metric.mem_ball.mp hz.2
  rw [dist_zero_right] at h
  refine ⟨?_, ?_⟩
  · rw [reciprocal, norm_neg, norm_inv, one_lt_inv_iff₀]
    exact ⟨norm_pos_iff.mpr (slitPlane_ne_zero hz.1), h⟩
  · simpa only [reciprocal, neg_neg] using inv_mem_slitPlane hz.1

/-- The negative reciprocal is an involution. -/
private theorem reciprocal_reciprocal (z : ℂ) : reciprocal (reciprocal z) = z := by
  simp [reciprocal]

/-- Preconnectedness of the exterior slit domain. -/
private theorem isPreconnected_exteriorDomain : IsPreconnected exteriorDomain := by
  have h : IsPreconnected innerDomain := by
    rw [innerDomain, inter_comm]
    exact (isPathConnected_ball_inter_slitPlane zero_lt_one).isConnected.isPreconnected
  have hC : ContinuousOn reciprocal innerDomain := fun z hz =>
    (analyticAt_reciprocal (slitPlane_ne_zero hz.1)).continuousAt.continuousWithinAt
  have hE : reciprocal '' innerDomain = exteriorDomain := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact reciprocal_mem_exteriorDomain hu
    · intro hz
      exact ⟨reciprocal z, reciprocal_mem_innerDomain hz, reciprocal_reciprocal z⟩
  rw [← hE]
  exact h.image _ hC

/-- Embed real points in the inner slit disk. -/
private theorem ofReal_mem_innerDomain {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ innerDomain := by
  refine ⟨Or.inl (by simpa using ht.1), ?_⟩
  rw [mem_ball, dist_zero_right, norm_real, Real.norm_of_nonneg ht.1.le]
  exact ht.2

/-- Euler derivative after a change of coordinates. -/
private theorem eulerTheta_comp_chart {φ f : ℂ → ℂ} {z s : ℂ} (hf : AnalyticAt ℂ f (φ z))
    (hφ : AnalyticAt ℂ φ z) (hD : z * deriv φ z = s * φ z) :
    eulerTheta (f ∘ φ) z = s * eulerTheta f (φ z) := by
  have h := hf.differentiableAt.hasDerivAt.comp z hφ.differentiableAt.hasDerivAt
  rw [eulerTheta, h.deriv, mul_left_comm, hD, eulerTheta]
  ring

/-- Derivative identity for the reciprocal chart. -/
private theorem reciprocal_chart_deriv {z : ℂ} (hz : z ≠ 0) :
    z * deriv reciprocal z = (-1 : ℂ) * reciprocal z := by
  have h : HasDerivAt reciprocal (-( -(1 : ℂ) / z ^ 2)) z := ((hasDerivAt_id z).inv hz).neg
  rw [h.deriv, reciprocal]
  field_simp [hz]

/-- Derivative identity for the negation chart. -/
private theorem neg_chart_deriv (z : ℂ) : z * deriv (fun z : ℂ => -z) z = 1 * -z := by
  have h : HasDerivAt (fun z : ℂ => -z) (-1) z := (hasDerivAt_id z).neg
  rw [h.deriv]
  ring

/-- Analyticity after composing with a coordinate chart. -/
private theorem analyticOnNhd_comp_chart {D E : Set ℂ} {φ f : ℂ → ℂ} (hφ : MapsTo φ D E)
    (haφ : AnalyticOnNhd ℂ φ D) (hf : AnalyticOnNhd ℂ f E) :
    AnalyticOnNhd ℂ (f ∘ φ) D := fun z hz => (hf (φ z) (hφ hz)).comp (haφ z hz)

/-- Transform a polynomial in the Euler operator under a chart. -/
private theorem thetaPoly_comp_chart_on {D E : Set ℂ} (hD : IsOpen D) {φ f : ℂ → ℂ}
    (hφ : MapsTo φ D E) (haφ : AnalyticOnNhd ℂ φ D) (hf : AnalyticOnNhd ℂ f E)
    {s : ℂ} (hs : s ≠ 0) (hDf : ∀ z ∈ D, z * deriv φ z = s * φ z) (A : Multiset ℂ) :
    EqOn (thetaPoly (generalizedThetaA A) (f ∘ φ))
      (fun z => s ^ A.card * thetaPoly (generalizedThetaA (A.map (· / s))) f (φ z)) D := by
  have hfφ := analyticOnNhd_comp_chart hφ haφ hf
  have hc (x : ℂ) (A : Multiset ℂ) : generalizedThetaA (x ::ₘ A) =
      (X + C x) * generalizedThetaA A := by simp [generalizedThetaA]
  induction A using Multiset.induction_on with
  | empty => intro z hz; simp [generalizedThetaA, thetaPoly, Function.comp_apply]
  | cons a A ih =>
    intro z hz
    have he := ih.deriv hD hz
    simp only [Multiset.card_cons, Multiset.map_cons, hc]
    rw [thetaPoly_mul_linear_on hfφ (generalizedThetaA_monic _) a hz,
      thetaPoly_mul_linear_on hf (generalizedThetaA_monic _) _ (show φ z ∈ E from hφ hz)]
    have he' : eulerTheta (thetaPoly (generalizedThetaA A) (f ∘ φ)) z =
        s ^ A.card * eulerTheta ((thetaPoly (generalizedThetaA (A.map (· / s))) f) ∘ φ) z := by
      rw [eulerTheta, he, eulerTheta]
      have hg := analyticOnNhd_comp_chart hφ haφ
        (analyticOnNhd_thetaPoly hf (generalizedThetaA (A.map (· / s)))) z hz
      have h := (hg.differentiableAt.hasDerivAt.const_mul (s ^ A.card)).deriv
      rw [show (fun z => s ^ A.card * thetaPoly (generalizedThetaA (A.map (· / s))) f (φ z)) =
          fun z => s ^ A.card * (thetaPoly (generalizedThetaA (A.map (· / s))) f ∘ φ) z from rfl, h]
      ring
    dsimp only
    rw [he', eulerTheta_comp_chart (analyticOnNhd_thetaPoly hf _ _ (hφ hz))
      (haφ z hz) (hDf z hz), ih hz, pow_succ]
    field_simp [hs]

/-- Transform iterated Euler derivatives under a chart. -/
private theorem iterate_theta_comp_chart_on {D E : Set ℂ} (hD : IsOpen D) {φ f : ℂ → ℂ}
    (hφ : MapsTo φ D E) (haφ : AnalyticOnNhd ℂ φ D) (hf : AnalyticOnNhd ℂ f E)
    {s : ℂ} (hDf : ∀ z ∈ D, z * deriv φ z = s * φ z) (k : ℕ) :
    EqOn (eulerTheta^[k] (f ∘ φ)) (fun z => s ^ k * (eulerTheta^[k] f) (φ z)) D := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have he := ih.deriv hD hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eulerTheta, he]
    have h := ((analyticOnNhd_comp_chart hφ haφ
      (analyticOnNhd_eulerTheta_iterate hf k) z hz).differentiableAt.hasDerivAt.const_mul
      (s ^ k)).deriv
    rw [show (fun z => s ^ k * (eulerTheta^[k] f) (φ z)) =
        (fun z => s ^ k * (eulerTheta^[k] f ∘ φ) z) from rfl, h]
    rw [show z * (s ^ k * deriv (eulerTheta^[k] f ∘ φ) z) =
        s ^ k * eulerTheta (eulerTheta^[k] f ∘ φ) z by rw [eulerTheta]; ring,
      eulerTheta_comp_chart ((analyticOnNhd_eulerTheta_iterate hf k) (φ z) (hφ hz))
        (haφ z hz) (hDf z hz), pow_succ]
    ring


/-- Upper parameters of the Frobenius series at infinity. -/
private def upperParameters {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (j : Fin (q + 1)) : Multiset ℂ :=
  a j ::ₘ (parametersOfFin b).map (fun x => 1 + a j - x)

/-- Lower parameters obtained by omitting the selected exponent. -/
private def lowerParameters {q : ℕ} (a : Fin (q + 1) → ℂ) (j : Fin (q + 1)) : Multiset ℂ :=
  ((parametersOfFin a).erase (a j)).map (fun x => 1 + a j - x)

/-- Number of upper parameters at infinity. -/
private theorem card_upperParameters {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (j : Fin (q + 1)) : (upperParameters a b j).card = q + 1 := by
  simp [upperParameters, parametersOfFin]

/-- Number of lower parameters at infinity. -/
private theorem card_lowerParameters {q : ℕ} (a : Fin (q + 1) → ℂ) (j : Fin (q + 1)) :
    (lowerParameters a j).card = q := by
  rw [lowerParameters, Multiset.card_map, Multiset.card_erase_of_mem (mem_parametersOfFin a j)]
  simp [parametersOfFin]

/-- Regularity of the reflected lower parameters. -/
private theorem lowerParameters_regular {q : ℕ} {a : Fin (q + 1) → ℂ}
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, a i - a j ≠ n) (j : Fin (q + 1)) :
    LowerParametersRegular (lowerParameters a j) := by
  have hainj : Function.Injective a := by
    intro i j h
    by_contra hij
    exact hdiff i j hij 0 (by simp [h])
  have hAnodup : (parametersOfFin a).Nodup := by
    simpa [parametersOfFin] using List.nodup_ofFn_ofInjective hainj
  intro z hz n he
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨hune, huA⟩ := hAnodup.mem_erase_iff.mp hu
  obtain ⟨i, rfl⟩ : ∃ i, a i = u := by
    simpa only [parametersOfFin, Multiset.mem_coe, List.mem_ofFn] using huA
  apply hdiff i j (fun h => hune (congrArg a h)) ((n : ℤ) + 1)
  push_cast
  linear_combination -he

/-- Reflected shift identity for the upper parameter polynomial. -/
private theorem upper_reflected_shift {q : ℕ} (a : Fin (q + 1) → ℂ) (j : Fin (q + 1)) :
    shiftParameters ((parametersOfFin a).map (· / (-1))) (a j) =
      (0 : ℂ) ::ₘ (lowerParameters a j).map (· - 1) := by
  conv_lhs => rw [← Multiset.cons_erase (mem_parametersOfFin a j)]
  simp only [shiftParameters, lowerParameters, Multiset.map_cons, Multiset.map_map, div_neg,
    div_one, neg_add_cancel]
  congr 1
  apply Multiset.map_congr rfl
  intro u hu
  simp only [Function.comp_apply]
  ring

/-- Reflected shift identity for the lower parameter polynomial. -/
private theorem lower_reflected_shift {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (j : Fin (q + 1)) :
    shiftParameters (((0 : ℂ) ::ₘ (parametersOfFin b).map (· - 1)).map (· / (-1))) (a j) =
      upperParameters a b j := by
  simp only [shiftParameters, upperParameters, Multiset.map_cons, Multiset.map_map,
    zero_div, zero_add]
  congr 1
  apply Multiset.map_congr rfl
  intro u hu
  simp only [Function.comp_apply]
  ring

/-- Relate the logarithm at infinity to the reciprocal coordinate. -/
private theorem infinityLog_eq_reciprocal {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (j : Fin (q + 1)) {z : ℂ} (hz : z ∈ exteriorDomain) :
    generalizedFrobeniusInfinityLog a b j (log (-z)) = reciprocal z ^ a j *
      generalizedHypergeometric (upperParameters a b j) (lowerParameters a j) (-reciprocal z) := by
  have hz0 : -z ≠ 0 := slitPlane_ne_zero hz.2
  have hne : (-log (-z)).im ≠ Real.pi := by
    rw [neg_im, log_im]
    linarith [neg_pi_lt_arg (-z)]
  have hlog : log (reciprocal z) = -log (-z) := by
    rw [reciprocal, ← inv_neg, log_inv _ (slitPlane_arg_ne_pi hz.2)]
  have hx0 : reciprocal z ≠ 0 := slitPlane_ne_zero (reciprocal_mem_innerDomain hz).1
  simp only [generalizedFrobeniusInfinityLog, generalizedHGNegativeLog, ite_eq_right hne,
    exp_neg, exp_log hz0, upperParameters, lowerParameters, reciprocal, inv_neg, neg_neg]
  rw [← show reciprocal z = -z⁻¹ from rfl, cpow_def_of_ne_zero hx0, hlog]
  congr 2
  ring

/-- Euler operator polynomials respect local equality. -/
private theorem thetaPoly_eqOn {D : Set ℂ} (hD : IsOpen D) {f g : ℂ → ℂ} (hfg : EqOn f g D)
    (P : ℂ[X]) : EqOn (thetaPoly P f) (thetaPoly P g) D := by
  intro z hz
  unfold thetaPoly
  exact Finset.sum_congr rfl fun k _ => congrArg (P.coeff k * ·) (iterate_theta_eqOn hD hfg k hz)

/-- Analyticity of the reflected hypergeometric function on the unit disk. -/
private theorem analyticOnNhd_unitBall_neg_hypergeometric {A B : Multiset ℂ}
    (h : A.card ≤ B.card + 1) : AnalyticOnNhd ℂ (fun u => generalizedHypergeometric A B (-u))
      (Metric.ball 0 1) := by
  have hφ : MapsTo (fun u : ℂ => -u) (Metric.ball 0 1) cutPlane := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact mem_cutPlane_of_norm_lt_one (by rwa [norm_neg])
  change AnalyticOnNhd ℂ (generalizedHypergeometric A B ∘ fun u : ℂ => -u) (Metric.ball 0 1)
  exact analyticOnNhd_comp_chart hφ (fun u _ => analyticAt_id.neg)
    (ordinary_analyticOnNhd_cutPlane h)

/-- Euler differential equation for the reflected hypergeometric function. -/
private theorem thetaODE_neg_hypergeometric {A B : Multiset ℂ} (h : A.card ≤ B.card + 1)
    {u : ℂ} (hu : u ∈ innerDomain) :
    let g : ℂ → ℂ := fun u => generalizedHypergeometric A B (-u)
    thetaPoly (generalizedThetaB B) g u = -u * thetaPoly (generalizedThetaA A) g u := by
  let f := generalizedHypergeometric A B
  have hφ : MapsTo (fun u : ℂ => -u) innerDomain cutPlane := by
    intro u hu
    have hb := Metric.mem_ball.mp hu.2
    rw [dist_zero_right] at hb
    exact mem_cutPlane_of_norm_lt_one (by rwa [norm_neg])
  have hA := ordinary_analyticOnNhd_cutPlane h
  have hO := generalizedHypergeometric_theta_ode' A B (Or.inl h) (z := -u) (by
    unfold generalizedAnalyticDomain
    split_ifs
    · exact mem_univ _
    · exact hφ hu)
  rw [GeneralizedODESolution] at hO
  dsimp only
  rw [generalizedThetaB_eq_generalizedThetaA]
  change thetaPoly (generalizedThetaA _) (f ∘ fun z => -z) u =
    -u * thetaPoly (generalizedThetaA A) (f ∘ fun z => -z) u
  have hc (p : Multiset ℂ) := thetaPoly_comp_chart_on isOpen_innerDomain hφ
    (fun z _ => analyticAt_id.neg) hA one_ne_zero (fun z _ => neg_chart_deriv z) p hu
  simp only [one_pow, div_one, Multiset.map_id', one_mul] at hc
  rw [hc, hc, ← generalizedThetaB_eq_generalizedThetaA]
  exact hO

end FrobeniusInfinity

open FrobeniusInfinity in
/-- The nonresonant infinity solutions form a fundamental system in their principal exterior domain.
-/
@[dlmf 16.8.E7]
theorem generalizedFrobeniusInfinity_fundamental {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (_hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, a i - a j ≠ n) :
    GeneralizedFundamentalSystem (parametersOfFin a) (parametersOfFin b)
      {z : ℂ | 1 < ‖z‖ ∧ -z ∈ Complex.slitPlane}
      (fun j z => generalizedFrobeniusInfinityLog a b j (Complex.log (-z))) := by
  classical
  let A₀ := parametersOfFin a
  let B₀ := parametersOfFin b
  let F (i : Fin (q + 1)) (z : ℂ) := generalizedFrobeniusInfinityLog a b i (log (-z))
  let A := upperParameters a b
  let B := lowerParameters a
  let G (i : Fin (q + 1)) (w : ℂ) := generalizedHypergeometric (A i) (B i) (-w)
  let H (i : Fin (q + 1)) (w : ℂ) := w ^ a i * G i w
  have hA₀ : A₀.card = q + 1 := by simp [A₀, parametersOfFin]
  have hB₀ : B₀.card = q := by simp [B₀, parametersOfFin]
  have hB₀theta : ((0 : ℂ) ::ₘ B₀.map (· - 1)).card = q + 1 := by simp [hB₀]
  have hcount (i : Fin (q + 1)) : (A i).card ≤ (B i).card + 1 := by
    change (upperParameters a b i).card ≤ (lowerParameters a i).card + 1
    rw [card_upperParameters, card_lowerParameters]
  have ha : Function.Injective a := by
    intro i j h
    by_contra hij
    exact hdiff i j hij 0 (by simp [h])
  have hG i : AnalyticOnNhd ℂ (G i) (Metric.ball 0 1) :=
    analyticOnNhd_unitBall_neg_hypergeometric (hcount i)
  have hG0 i : G i 0 = 1 := by
    simpa only [G, neg_zero] using ordinary_apply_zero (hcount i) (lowerParameters_regular hdiff i)
  have hH i : AnalyticOnNhd ℂ (H i) innerDomain := fun w hw =>
    (analyticAt_id.cpow analyticAt_const hw.1).mul (hG i w hw.2)
  have hF i : EqOn (F i) (H i ∘ reciprocal) exteriorDomain := fun z hz =>
    infinityLog_eq_reciprocal a b i hz
  have hφ : MapsTo reciprocal exteriorDomain innerDomain :=
    fun z hz => reciprocal_mem_innerDomain hz
  have hn {z : ℂ} (hz : z ∈ exteriorDomain) : z ≠ 0 := fun h => by
    have := hz.1
    rw [h, norm_zero] at this
    norm_num at this
  have haφ : AnalyticOnNhd ℂ reciprocal exteriorDomain := fun z hz => analyticAt_reciprocal (hn hz)
  have hFa i : AnalyticOnNhd ℂ (F i) exteriorDomain := fun z hz =>
    (analyticOnNhd_comp_chart hφ haφ (hH i) z hz).congr
      ((hF i).eventuallyEq_of_mem (isOpen_exteriorDomain.mem_nhds hz)).symm
  have hFe (i : Fin (q + 1)) (z : ℂ) (hz : z ∈ exteriorDomain) :
      GeneralizedODESolution A₀ B₀ (F i) z := by
    let w := reciprocal z
    have hw : w ∈ innerDomain := hφ hz
    have hTransform (P : Multiset ℂ) :
        thetaPoly (generalizedThetaA P) (F i) z =
          (-1 : ℂ) ^ P.card * (w ^ a i * thetaPoly
            (generalizedThetaA (shiftParameters (P.map (· / (-1))) (a i))) (G i) w) := by
      rw [thetaPoly_eqOn isOpen_exteriorDomain (hF i) _ hz,
        thetaPoly_comp_chart_on isOpen_exteriorDomain hφ haφ (hH i) (s := -1) (by norm_num)
          (fun w hw => reciprocal_chart_deriv (hn hw)) P hz]
      change (-1 : ℂ) ^ P.card * thetaPoly (generalizedThetaA (P.map (· / (-1))))
        (fun u => u ^ a i * G i u) w = _
      rw [thetaPoly_shift_cpow_on isOpen_innerDomain inter_subset_left
        ((hG i).mono inter_subset_right) (a i) _ hw]
    rw [GeneralizedODESolution, generalizedThetaB_eq_generalizedThetaA,
      hTransform, lower_reflected_shift, hTransform, upper_reflected_shift, hA₀, hB₀theta,
      ← generalizedThetaB_eq_generalizedThetaA,
      thetaODE_neg_hypergeometric (hcount i) hw]
    change (-1 : ℂ) ^ (q + 1) * (w ^ a i * thetaPoly (generalizedThetaA (A i)) (G i) w) =
      z * ((-1 : ℂ) ^ (q + 1) * (w ^ a i * (-w * thetaPoly (generalizedThetaA (A i)) (G i) w)))
    have he : z * -w = 1 := by simp [w, reciprocal, hn hz]
    rw [show z * ((-1 : ℂ) ^ (q + 1) * (w ^ a i *
        (-w * thetaPoly (generalizedThetaA (A i)) (G i) w))) =
      (z * -w) * ((-1 : ℂ) ^ (q + 1) * (w ^ a i * thetaPoly (generalizedThetaA (A i)) (G i) w)) by
        ring, he, one_mul]
  obtain ⟨w, hw, hdet⟩ := exists_thetaJet_det_ne_zero isOpen_innerDomain
    inter_subset_left inter_subset_right (Metric.mem_ball_self zero_lt_one)
    (fun _ ht => ofReal_mem_innerDomain ht) ha hG hG0
  let z := reciprocal w
  have hz : z ∈ exteriorDomain := reciprocal_mem_exteriorDomain hw
  let W : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := fun k i => (eulerTheta^[k.val] (H i)) w
  have hW : W.det ≠ 0 := hdet fun i w => rfl
  have hJ : (fun k i => (eulerTheta^[k.val] (F i)) z : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) =
      Matrix.diagonal (fun k : Fin (q + 1) => (-1 : ℂ) ^ k.val) * W := by
    ext k i
    rw [Matrix.diagonal_mul, iterate_theta_eqOn isOpen_exteriorDomain (hF i) k.val hz,
      iterate_theta_comp_chart_on isOpen_exteriorDomain hφ haφ (hH i) (s := -1)
        (fun w hw => reciprocal_chart_deriv (hn hw)) k.val hz]
    change _ * (eulerTheta^[k.val] (H i)) (reciprocal (reciprocal w)) = _
    rw [reciprocal_reciprocal]
  refine generalizedFundamentalSystem_of_det (n := q + 1) (by rw [hB₀]) (by rw [hA₀, hB₀])
    isOpen_exteriorDomain isPreconnected_exteriorDomain (fun z hz => ⟨hn hz, ?_⟩)
    (fun i => ⟨hFa i, hFe i⟩) hz ?_
  · intro h
    have hh := hz.1
    rw [h, norm_one] at hh
    exact (lt_irrefl _ hh)
  · rw [hJ, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by norm_num)) hW


end DLMF.Hypergeometric
