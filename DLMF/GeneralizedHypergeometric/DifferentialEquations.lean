/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.GeneralizedHypergeometric.AnalyticProperties
import DLMF.GeneralizedHypergeometric.Convergence
public import DLMF.GeneralizedHypergeometric.Derivatives
public import DLMFMathlib.Analysis.ODE.Singularities
public import DLMF.Hypergeometric.Basic.GeneralizedEquation
import Mathlib.Algebra.Group.ForwardDiff
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
public import DLMF.GeneralizedHypergeometric.DifferentialOperators

/-!
# Differential equations of `ₚF_q` (DLMF §16.8)

The singularities and order of the differential equation of `ₚF_q`, its Frobenius fundamental
systems at `0` and `∞`, and the connection formulas at infinity. The normalized and expanded
equations and the Frobenius solutions are defined in
`DLMF.GeneralizedHypergeometric.DifferentialOperators`.

## Main results

* `generalizedHypergeometric_ode_singularities_entire`,
  `generalizedHypergeometric_ode_singularities_balanced`: the classification of the singularities
  for `p ≤ q` and `p = q + 1` (the primed forms drop the regularity hypothesis).
* `generalizedHypergeometric_ode_nominal_order`: the nominal operator order is `max(p, q + 1)`.
* `generalizedFrobeniusZero_fundamental`, `generalizedFrobeniusInfinity_fundamental`: fundamental
  systems at `0` and `∞`.
* `generalizedFrobeniusZero_resonant`, `generalizedFrobeniusInfinity_resonant`: logarithmic
  fundamental systems in the resonant cases.
* `generalizedHypergeometric_infinity_connection`,
  `generalizedHypergeometric_centered_infinity_connection`: connection formulas, DLMF 16.8.8–16.8.9.

## Implementation notes

Singularities are
classified by their coefficient germs: removable parameter specializations are allowed, and
`q = 0` is not declared singular at zero. Fundamental systems include resonant logarithmic
Frobenius series. Connection formulas retain correlated logarithm sheets; a displaced center
uses the common connected principal component rather than unrelated cut determinations. The
order computation uses Mathlib's degree formula for products of monic polynomials, including
empty parameter multisets.
-/

public section
open Complex Filter Set Finset Polynomial
open scoped Topology Real fwdDiff
noncomputable section
namespace DLMF.Hypergeometric

/-! ### Singularities of the expanded equation -/

/-- The common denominator of the normalized coefficients `generalizedODECoeff`. -/
private def generalizedODEDen (a b : Multiset ℂ) (z : ℂ) : ℂ :=
  generalizedThetaDCoeff (generalizedThetaB b) (generalizedODEOrder a
      b) * z ^ generalizedODEOrder a b -
    generalizedThetaDCoeff (generalizedThetaA a) (generalizedODEOrder a
        b) * z ^ (generalizedODEOrder a b + 1)

/-- The finite difference `∑ₘ (j choose m) (-1)^(j-m) P(-m)` of a theta polynomial. -/
private def generalizedThetaFinDiff (P : ℂ[X]) (j : ℕ) : ℂ :=
  ∑ m ∈ range (j + 1), (j.choose m : ℂ) * (-1) ^ (j - m) * P.eval (-(m : ℂ))

/-- The normalized operator as one quotient by the common denominator. -/
private lemma linearODEValue_genODECoeff (a b : Multiset ℂ) (f : ℂ → ℂ) {z : ℂ}
    (hz : generalizedODEDen a b z ≠ 0) :
    Complex.linearODEValue (generalizedODECoeff a b) f z =
      (∑ i ∈ range (generalizedODEOrder a b + 1),
        (generalizedThetaDCoeff (generalizedThetaB b) i * z ^ i - generalizedThetaDCoeff
            (generalizedThetaA a) i * z ^ (i + 1)) *
          iteratedDeriv i f z) / generalizedODEDen a b z := by
  rw [eq_div_iff hz, Complex.linearODEValue, sum_range_succ, add_mul, sum_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (generalizedThetaDCoeff (generalizedThetaB b) i * z ^ i
      -
    generalizedThetaDCoeff (generalizedThetaA a) i * z ^ (i + 1)) * iteratedDeriv i f z)]
  have : ∀ j : Fin (generalizedODEOrder a b), generalizedODECoeff a b j z * iteratedDeriv j f z *
      generalizedODEDen a b z = (generalizedThetaDCoeff (generalizedThetaB b) j * z ^ (j : ℕ) -
        generalizedThetaDCoeff (generalizedThetaA a) j * z ^ ((j : ℕ) +
            1)) * iteratedDeriv j f z := by
    intro j
    simp only [generalizedODECoeff]
    rw [show generalizedThetaDCoeff (generalizedThetaB b) (generalizedODEOrder a b) * z ^
        generalizedODEOrder a b -
      generalizedThetaDCoeff (generalizedThetaA a) (generalizedODEOrder a
          b) * z ^ (generalizedODEOrder a b + 1) =
        generalizedODEDen a b z from rfl]
    field_simp
  rw [sum_congr rfl fun j _ => this j]
  simp only [generalizedODEDen]
  ring

/-- The theta polynomials have degree at most the nominal order. -/
private lemma generalizedThetaB_natDegree_le (a b : Multiset ℂ) :
    (generalizedThetaB b).natDegree ≤ generalizedODEOrder a b := by
  rw [generalizedThetaB_eq_generalizedThetaA, generalizedThetaA_natDegree]
  simp [generalizedODEOrder]

/-- The upper theta polynomial has degree at most the nominal order. -/
private lemma generalizedThetaA_natDegree_le (a b : Multiset ℂ) :
    (generalizedThetaA a).natDegree ≤ generalizedODEOrder a b := by
  rw [generalizedThetaA_natDegree]
  simp [generalizedODEOrder]

/-- The Euler operator acts diagonally on finite sums of negative powers. -/
private lemma eulerTheta_sum_zpow (w : ℕ → ℂ) (N : ℕ) :
    eulerTheta (fun z => ∑ m ∈ range N, w m * z ^ (-(m : ℤ))) =
      fun z => ∑ m ∈ range N, (w m * (-(m : ℂ))) * z ^ (-(m : ℤ)) := by
  funext z
  unfold eulerTheta
  by_cases hz : z = 0
  · subst hz
    rw [zero_mul]
    refine (sum_eq_zero fun m _ => ?_).symm
    rcases m with _ | m
    · simp
    · rw [zero_zpow _ (by omega)]; ring
  · rw [deriv_fun_sum fun m _ => ((differentiableAt_zpow).mpr (Or.inl hz)).const_mul _,
      mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [deriv_const_mul _ ((differentiableAt_zpow).mpr (Or.inl hz)), deriv_zpow]
    have : z * z ^ (-(m : ℤ) - 1) = z ^ (-(m : ℤ)) := by
      rw [zpow_sub_one₀ hz]; field_simp
    push_cast
    linear_combination (w m * (-(m : ℂ))) * this

/-- Iterates of the Euler operator on finite sums of negative powers. -/
private lemma eulerTheta_iterate_sum_zpow (w : ℕ → ℂ) (N k : ℕ) :
    eulerTheta^[k] (fun z => ∑ m ∈ range N, w m * z ^ (-(m : ℤ))) =
      fun z => ∑ m ∈ range N, (w m * (-(m : ℂ)) ^ k) * z ^ (-(m : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, eulerTheta_sum_zpow]
    funext z
    refine sum_congr rfl fun m _ => ?_
    ring

/-- Theta polynomials on finite sums of negative powers. -/
private lemma thetaPoly_sum_zpow (P : ℂ[X]) (w : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    thetaPoly P (fun z => ∑ m ∈ range N, w m * z ^ (-(m : ℤ))) z =
      ∑ m ∈ range N, w m * P.eval (-(m : ℂ)) * z ^ (-(m : ℤ)) := by
  unfold thetaPoly
  simp only [eulerTheta_iterate_sum_zpow, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [P.eval_eq_sum_range, mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- The normalized monomials of the reciprocal change of variable as sums of negative powers. -/
private lemma inv_sub_pow_div_eq_sum (u : ℂ) (j : ℕ) :
    (fun z : ℂ => (z⁻¹ - u) ^ j / j.factorial) = fun z =>
      ∑ m ∈ range (j + 1), ((j.choose m : ℂ) * (-u) ^ (j - m) / j.factorial) *
        z ^ (-(m : ℤ)) := by
  funext z
  rw [sub_eq_add_neg, add_pow, sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [zpow_neg, zpow_natCast, inv_pow]
  ring

/-- The unnormalized reciprocal coefficients of the generalized hypergeometric equation. -/
private lemma linearODEReciprocalRaw_genODECoeff (a b : Multiset ℂ) (j : ℕ) {u : ℂ}
    (hu : u ≠ 0) (hd : generalizedODEDen a b u⁻¹ ≠ 0) :
    Complex.linearODEReciprocalRaw (generalizedODECoeff a b) j u =
      u ^ j / j.factorial * (generalizedThetaFinDiff (generalizedThetaB b) j -
        u⁻¹ * generalizedThetaFinDiff (generalizedThetaA a) j) / generalizedODEDen a b u⁻¹ := by
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hz : u⁻¹ ∈ ({0}ᶜ : Set ℂ) := inv_ne_zero hu
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => (z⁻¹ - u) ^ j / j.factorial) {0}ᶜ := fun z hz =>
    (((analyticAt_inv hz).sub analyticAt_const).pow j).div_const
  unfold Complex.linearODEReciprocalRaw
  rw [linearODEValue_genODECoeff a b _ hd]
  congr 1
  have hsum : ∀ P : ℂ[X], P.natDegree ≤ generalizedODEOrder a b → thetaPoly P
      (fun z : ℂ => (z⁻¹ - u) ^ j / j.factorial) u⁻¹ = ∑ i ∈ range (generalizedODEOrder a b + 1),
        generalizedThetaDCoeff P i * u⁻¹ ^ i *
          iteratedDeriv i (fun z : ℂ => (z⁻¹ - u) ^ j / j.factorial) u⁻¹ :=
    fun P hP => thetaPoly_eq_sum_iteratedDeriv_on hU hg P hP hz
  have hB := hsum _ (generalizedThetaB_natDegree_le a b)
  have hA := hsum _ (generalizedThetaA_natDegree_le a b)
  rw [inv_sub_pow_div_eq_sum, thetaPoly_sum_zpow] at hB hA
  rw [← inv_sub_pow_div_eq_sum] at hB hA
  have hsplit : ∑ i ∈ range (generalizedODEOrder a b + 1),
      (generalizedThetaDCoeff (generalizedThetaB b) i * u⁻¹ ^ i - generalizedThetaDCoeff
          (generalizedThetaA a) i *
        u⁻¹ ^ (i + 1)) * iteratedDeriv i (fun z : ℂ => (z⁻¹ - u) ^ j / j.factorial) u⁻¹ =
      (∑ i ∈ range (generalizedODEOrder a b + 1), generalizedThetaDCoeff (generalizedThetaB b) i *
          u⁻¹ ^ i *
        iteratedDeriv i (fun z : ℂ => (z⁻¹ - u) ^ j / j.factorial) u⁻¹) -
      u⁻¹ * ∑ i ∈ range (generalizedODEOrder a b + 1), generalizedThetaDCoeff (generalizedThetaA
          a) i * u⁻¹ ^ i *
        iteratedDeriv i (fun z : ℂ => (z⁻¹ - u) ^ j / j.factorial) u⁻¹ := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit, ← hB, ← hA]
  unfold generalizedThetaFinDiff
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmj : m ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hp : (-u) ^ (j - m) * u⁻¹ ^ (-(m : ℤ)) = (-1) ^ (j - m) * u ^ j := by
    rw [inv_zpow', neg_neg, zpow_natCast, neg_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hmj]
  linear_combination ((j.choose m : ℂ) / j.factorial *
    ((generalizedThetaB b).eval (-(m : ℂ)) - u⁻¹ * (generalizedThetaA a).eval (-(m : ℂ)))) * hp

/-- Finite differences vanish above the degree. -/
private lemma generalizedThetaFinDiff_eq_zero_of_natDegree_lt (P : ℂ[X]) {j : ℕ}
    (hj : P.natDegree < j) : generalizedThetaFinDiff P j = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P := P.comp (-X)) (n := j) (by simpa [natDegree_comp] using hj)) 0
  rw [Pi.zero_apply, fwdDiff_iter_eq_sum_shift] at h
  rw [← h]
  unfold generalizedThetaFinDiff
  refine sum_congr rfl fun m _ => ?_
  simp [zsmul_eq_mul, mul_comm]

/-- The top finite difference of a monic polynomial. -/
private lemma generalizedThetaFinDiff_natDegree_of_monic (P : ℂ[X]) (hP : P.Monic) :
    generalizedThetaFinDiff P P.natDegree = (-1) ^ P.natDegree * P.natDegree.factorial := by
  have h := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial (P.comp (-X))) 0
  have hd : (P.comp (-X)).natDegree = P.natDegree := by simp [natDegree_comp]
  have hl : (P.comp (-X)).leadingCoeff = (-1) ^ P.natDegree := by
    rw [leadingCoeff_comp (by simp), hP.leadingCoeff]; simp
  rw [hd, hl, fwdDiff_iter_eq_sum_shift] at h
  unfold generalizedThetaFinDiff
  rw [show ∑ m ∈ range (P.natDegree + 1), (P.natDegree.choose m : ℂ) * (-1) ^ (P.natDegree - m) *
      P.eval (-(m : ℂ)) = ∑ k ∈ range (P.natDegree + 1),
        ((-1 : ℤ) ^ (P.natDegree - k) * P.natDegree.choose k) • (P.comp (-X)).eval (0 + k • 1) from
    sum_congr rfl fun m _ => by simp [zsmul_eq_mul, mul_comm], h]
  simp

/-- Top coefficients of the theta polynomials and the denominator for `p ≤ q`. -/
private lemma generalizedODEDen_of_card_le {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    generalizedODEOrder a b = b.card + 1 ∧ generalizedODEDen a b z = z ^ generalizedODEOrder a b ∧
      generalizedThetaFinDiff (generalizedThetaB b) (generalizedODEOrder a b) =
        (-1) ^ generalizedODEOrder a b * (generalizedODEOrder a b).factorial ∧
      generalizedThetaFinDiff (generalizedThetaA a) (generalizedODEOrder a b) = 0 := by
  have hn : generalizedODEOrder a b = b.card + 1 := by simp [generalizedODEOrder]; omega
  have hBdeg : (generalizedThetaB b).natDegree = generalizedODEOrder a b := by
    rw [generalizedThetaB_eq_generalizedThetaA, generalizedThetaA_natDegree, hn]; simp
  have hBm : (generalizedThetaB
      b).Monic := by rw [generalizedThetaB_eq_generalizedThetaA]; exact generalizedThetaA_monic _
  have hAdeg : (generalizedThetaA a).natDegree < generalizedODEOrder a b := by
    rw [generalizedThetaA_natDegree, hn]; omega
  refine ⟨hn, ?_, ?_, generalizedThetaFinDiff_eq_zero_of_natDegree_lt _ hAdeg⟩
  · simp only [generalizedODEDen]
    rw [← hBdeg, generalizedThetaDCoeff_natDegree_of_monic _ hBm, hBdeg,
      generalizedThetaDCoeff_eq_zero_of_natDegree_lt _ hAdeg]
    ring
  · rw [← hBdeg, generalizedThetaFinDiff_natDegree_of_monic _ hBm]

/-- Top coefficients of the theta polynomials and the denominator for `p = q + 1`. -/
private lemma generalizedODEDen_of_card_eq {a b : Multiset ℂ} (h : a.card = b.card + 1) (z : ℂ) :
    generalizedODEOrder a b = b.card + 1 ∧
      generalizedODEDen a b z = z ^ generalizedODEOrder a b * (1 - z) ∧
      generalizedThetaFinDiff (generalizedThetaB b) (generalizedODEOrder a b) =
        (-1) ^ generalizedODEOrder a b * (generalizedODEOrder a b).factorial ∧
      generalizedThetaFinDiff (generalizedThetaA a) (generalizedODEOrder a b) =
        (-1) ^ generalizedODEOrder a b * (generalizedODEOrder a b).factorial := by
  have hn : generalizedODEOrder a b = b.card + 1 := by simp [generalizedODEOrder, h]
  have hBdeg : (generalizedThetaB b).natDegree = generalizedODEOrder a b := by
    rw [generalizedThetaB_eq_generalizedThetaA, generalizedThetaA_natDegree, hn]; simp
  have hBm : (generalizedThetaB
      b).Monic := by rw [generalizedThetaB_eq_generalizedThetaA]; exact generalizedThetaA_monic _
  have hAdeg : (generalizedThetaA a).natDegree = generalizedODEOrder a b := by
    rw [generalizedThetaA_natDegree, hn, h]
  refine ⟨hn, ?_, ?_, ?_⟩
  · simp only [generalizedODEDen]
    rw [← hBdeg, generalizedThetaDCoeff_natDegree_of_monic _ hBm, hBdeg, ← hAdeg,
      generalizedThetaDCoeff_natDegree_of_monic _ (generalizedThetaA_monic a), hAdeg]
    ring
  · rw [← hBdeg, generalizedThetaFinDiff_natDegree_of_monic _ hBm]
  · rw [← hAdeg, generalizedThetaFinDiff_natDegree_of_monic _ (generalizedThetaA_monic a)]

/-- Ordinary behavior where the common denominator does not vanish. -/
private lemma linearODEOrdinaryAt_genODECoeff {a b : Multiset ℂ} {z₀ : ℂ}
    (hz : generalizedODEDen a b z₀ ≠ 0) : Complex.LinearODEOrdinaryAt (generalizedODECoeff a
        b) z₀ := by
  intro j
  refine ⟨generalizedODECoeff a b j, ?_, Filter.EventuallyEq.rfl⟩
  have hd : AnalyticAt ℂ (generalizedODEDen a b) z₀ := by unfold generalizedODEDen; fun_prop
  exact AnalyticAt.div (by fun_prop) hd hz

/-- At most regular behavior is implied by ordinary behavior. -/
private lemma linearODEAtMostRegularAt_of_ordinaryAt {n : ℕ} {c : Fin n → ℂ → ℂ} {z₀ : ℂ}
    (h : Complex.LinearODEOrdinaryAt c z₀) : Complex.LinearODEAtMostRegularAt c z₀ := by
  intro j
  obtain ⟨g, hg, hev⟩ := h j
  refine ⟨fun z => (z - z₀) ^ (n - j.val) * g z, by fun_prop, ?_⟩
  filter_upwards [hev] with z hz
  rw [hz]

/-- The classification for `p ≤ q`, without the regularity hypothesis on the lower parameters. -/
theorem generalizedHypergeometric_ode_singularities_entire' (a b : Multiset ℂ)
    (h : a.card ≤ b.card) :
    Complex.LinearODEAtMostRegularAt (generalizedODECoeff a b) 0 ∧
    Complex.LinearODEIrregularAtInfinity (generalizedODECoeff a b) ∧
    ∀ z : ℂ, z ≠ 0 → Complex.LinearODEOrdinaryAt (generalizedODECoeff a b) z := by
  have hD := generalizedODEDen_of_card_le h
  set n := generalizedODEOrder a b with hndef
  refine ⟨fun j => ?_, ?_, fun z hz => linearODEOrdinaryAt_genODECoeff (by
    rw [(hD z).2.1]; exact pow_ne_zero _ hz)⟩
  · refine ⟨fun z => generalizedThetaDCoeff (generalizedThetaB b) j - generalizedThetaDCoeff
      (generalizedThetaA a) j * z,
      by fun_prop, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    simp only [generalizedODECoeff]
    rw [show generalizedThetaDCoeff (generalizedThetaB b) (generalizedODEOrder a b) * z ^
        generalizedODEOrder a b -
      generalizedThetaDCoeff (generalizedThetaA a) (generalizedODEOrder a
          b) * z ^ (generalizedODEOrder a b + 1) =
        generalizedODEDen a b z from rfl, (hD z).2.1, sub_zero,
      show z ^ generalizedODEOrder a b = z ^ (n - j.val) * z ^ j.val by
        rw [← pow_add, Nat.sub_add_cancel j.is_lt.le]]
    field_simp
    ring
  · -- the coefficient of order `p` has a pole beyond the regular order
    have hp : a.card < n := by rw [(hD 0).1]; omega
    have hnot : ¬Complex.LinearODEAtMostRegularAt
        (Complex.linearODEReciprocalCoeff (generalizedODECoeff a b)) 0 := by
      intro H
      obtain ⟨g, hg, hev⟩ := H ⟨a.card, hp⟩
      set K := generalizedThetaFinDiff (generalizedThetaB b) a.card
      have hA : generalizedThetaFinDiff (generalizedThetaA
          a) a.card = (-1) ^ a.card * a.card.factorial := by
        have := generalizedThetaFinDiff_natDegree_of_monic _ (generalizedThetaA_monic a)
        rwa [generalizedThetaA_natDegree] at this
      have hev' : (fun u => u * g u) =ᶠ[𝓝[≠] (0 : ℂ)] fun u =>
          (-1) ^ n * (u * K / a.card.factorial - (-1) ^ a.card) := by
        filter_upwards [hev, self_mem_nhdsWithin] with u hu hu0
        have hu0 : u ≠ 0 := hu0
        have hd : generalizedODEDen a b u⁻¹ ≠ 0 := by
          rw [(hD _).2.1]; exact pow_ne_zero _ (inv_ne_zero hu0)
        rw [← hu]
        simp only [Complex.linearODEReciprocalCoeff, ← hndef]
        rw [linearODEReciprocalRaw_genODECoeff a b _ hu0 hd,
          linearODEReciprocalRaw_genODECoeff a b _ hu0 hd, (hD 0).2.2.1, (hD 0).2.2.2, hA,
          (hD u⁻¹).2.1]
        have hf : (a.card.factorial : ℂ) ≠ 0 := by exact_mod_cast a.card.factorial_ne_zero
        have hf' : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
        have hpow : u ^ n = u ^ (n - a.card) * u ^ a.card := by
          rw [← pow_add, Nat.sub_add_cancel hp.le]
        simp only [sub_zero, mul_zero, hpow]
        field_simp
        rw [show ((-1 : ℂ) ^ n) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; simp]
        ring
      have h1 : Filter.Tendsto (fun u => u * g u) (𝓝[≠] (0 : ℂ)) (𝓝 (0 * g 0)) :=
        ((continuous_id.continuousAt).mul hg.continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      have h2 : Filter.Tendsto (fun u : ℂ => (-1) ^ n * (u * K / a.card.factorial -
          (-1) ^ a.card)) (𝓝[≠] (0 : ℂ)) (𝓝 ((-1) ^ n * (0 * K / a.card.factorial -
            (-1) ^ a.card))) :=
        (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
      have := tendsto_nhds_unique (h1.congr' hev') h2
      simp only [zero_mul, zero_div, zero_sub, mul_neg] at this
      exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (by norm_num)))) this.symm
    exact ⟨fun H => hnot (linearODEAtMostRegularAt_of_ordinaryAt H), hnot⟩

/-- The classification for `p = q + 1`, without the regularity hypothesis on the lower
parameters. -/
theorem generalizedHypergeometric_ode_singularities_balanced' (a b : Multiset ℂ)
    (h : a.card = b.card + 1) :
    Complex.LinearODEAtMostRegularAt (generalizedODECoeff a b) 0 ∧
    Complex.LinearODEAtMostRegularAt (generalizedODECoeff a b) 1 ∧
    Complex.LinearODEAtMostRegularAtInfinity (generalizedODECoeff a b) ∧
    ∀ z : ℂ, z ≠ 0 → z ≠ 1 → Complex.LinearODEOrdinaryAt (generalizedODECoeff a b) z := by
  have hD := generalizedODEDen_of_card_eq h
  set n := generalizedODEOrder a b with hndef
  have hden : ∀ z, generalizedODEDen a b z = z ^ n * (1 - z) := fun z => (hD z).2.1
  have hc : ∀ (j : Fin n) z, generalizedODECoeff a b j z = (generalizedThetaDCoeff
      (generalizedThetaB b) j * z ^ j.val -
      generalizedThetaDCoeff (generalizedThetaA a) j * z ^ (j.val + 1)) / (z ^ n * (1 -
          z)) := fun j z => by
    rw [← hden]; rfl
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun z hz hz1 =>
    linearODEOrdinaryAt_genODECoeff (by
      rw [hden]; exact mul_ne_zero (pow_ne_zero _ hz) (sub_ne_zero.mpr (Ne.symm hz1)))⟩
  · refine ⟨fun z => (generalizedThetaDCoeff (generalizedThetaB b) j - generalizedThetaDCoeff
      (generalizedThetaA a) j * z) /
      (1 - z), AnalyticAt.div (by fun_prop) (by fun_prop) (by norm_num), ?_⟩
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 1 := nhdsWithin_le_nhds
      (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1))
    filter_upwards [self_mem_nhdsWithin, h1] with z hz hz1
    have hz0 : z ≠ 0 := hz
    have hz1' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    rw [hc, show z ^ n = z ^ (n - j.val) * z ^ j.val by
        rw [← pow_add, Nat.sub_add_cancel j.is_lt.le]]
    field_simp
    ring
  · refine ⟨fun z => -((z - 1) ^ (n - j.val - 1) * (generalizedThetaDCoeff (generalizedThetaB b) j *
      z ^ j.val -
      generalizedThetaDCoeff (generalizedThetaA a) j * z ^ (j.val + 1))) / z ^ n,
      AnalyticAt.div (by fun_prop) (by fun_prop) (by norm_num), ?_⟩
    have h0 : ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ≠ 0 := nhdsWithin_le_nhds
      (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0))
    filter_upwards [self_mem_nhdsWithin, h0] with z hz hz0
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have hz1' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    rw [hc, show (z - 1) ^ (n - j.val) = (z - 1) ^ (n - j.val - 1) * (z - 1) by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt j.is_lt)]]
    field_simp
    ring
  · set KB := generalizedThetaFinDiff (generalizedThetaB b) j
    set KA := generalizedThetaFinDiff (generalizedThetaA a) j
    refine ⟨fun u => (u * KB - KA) / (j.val.factorial * (-1) ^ n * (u - 1)),
      AnalyticAt.div (by fun_prop) (by fun_prop) (by
        simp only [zero_sub, mul_neg, mul_one, ne_eq, neg_eq_zero]
        exact mul_ne_zero (by exact_mod_cast j.val.factorial_ne_zero)
          (pow_ne_zero _ (by norm_num))), ?_⟩
    have h1 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ 1 := nhdsWithin_le_nhds
      (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1))
    filter_upwards [self_mem_nhdsWithin, h1] with u hu hu1
    have hu0 : u ≠ 0 := hu
    have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hd : generalizedODEDen a b u⁻¹ ≠ 0 := by
      rw [hden]
      refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu0)) ?_
      rw [sub_ne_zero]; intro h1; apply hu1; rw [← inv_inv u, ← h1, inv_one]
    simp only [Complex.linearODEReciprocalCoeff]
    simp only [← hndef]
    rw [linearODEReciprocalRaw_genODECoeff a b _ hu0 hd,
      linearODEReciprocalRaw_genODECoeff a b _ hu0 hd, (hD 0).2.2.1, (hD 0).2.2.2, hden]
    have hf : (j.val.factorial : ℂ) ≠ 0 := by exact_mod_cast j.val.factorial_ne_zero
    have hf' : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hpow : u ^ n = u ^ (n - j.val) * u ^ j.val := by
      rw [← pow_add, Nat.sub_add_cancel j.is_lt.le]
    have hs : (1 : ℂ) - u⁻¹ ≠ 0 := by
      rw [sub_ne_zero]; intro h1; apply hu1; rw [← inv_inv u, ← h1, inv_one]
    simp only [sub_zero, hpow]
    field_simp
    ring

/-- Zero is at most regular, infinity is irregular, and there are no other singularities for p≤q. -/
theorem generalizedHypergeometric_ode_singularities_entire (a b : Multiset ℂ) (h : a.card ≤ b.card)
    (_hb : LowerParametersRegular b) :
    Complex.LinearODEAtMostRegularAt (generalizedODECoeff a b) 0 ∧
    Complex.LinearODEIrregularAtInfinity (generalizedODECoeff a b) ∧
    ∀ z : ℂ, z ≠ 0 → Complex.LinearODEOrdinaryAt (generalizedODECoeff a b) z :=
  generalizedHypergeometric_ode_singularities_entire' a b h

/-- Zero, one and infinity are at most regular; removable parameter degeneracies are retained. -/
theorem generalizedHypergeometric_ode_singularities_balanced (a b : Multiset ℂ)
    (h : a.card = b.card + 1)
    (_hb : LowerParametersRegular b) :
    Complex.LinearODEAtMostRegularAt (generalizedODECoeff a b) 0 ∧
    Complex.LinearODEAtMostRegularAt (generalizedODECoeff a b) 1 ∧
    Complex.LinearODEAtMostRegularAtInfinity (generalizedODECoeff a b) ∧
    ∀ z : ℂ, z ≠ 0 → z ≠ 1 → Complex.LinearODEOrdinaryAt (generalizedODECoeff a b) z :=
  generalizedHypergeometric_ode_singularities_balanced' a b h

/-- The nominal operator order is max(p,q+1), independently of lower-order equations for special
solutions. -/
theorem generalizedHypergeometric_ode_nominal_order (a b : Multiset ℂ) :
    max (generalizedThetaA a).natDegree (generalizedThetaB
        b).natDegree = generalizedODEOrder a b := by
  have hA (c : Multiset ℂ) : (generalizedThetaA c).natDegree = c.card := by
    unfold generalizedThetaA
    -- Mathlib's monic-product degree formula also covers the empty product.
    rw [Polynomial.natDegree_multiset_prod_of_monic]
    · simp only [Multiset.map_map, Function.comp_def, Polynomial.natDegree_X_add_C,
        Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hP
      exact Polynomial.monic_X_add_C x
  have hB : generalizedThetaB b = generalizedThetaA ((0 : ℂ) ::ₘ b.map (fun x => x - 1)) := by
    simp only [generalizedThetaB, generalizedThetaA, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.C_0, add_zero, Multiset.map_map, Function.comp_def]
  rw [hB, hA, hA]
  simp only [Multiset.card_cons, Multiset.card_map, generalizedODEOrder]

/-- The full nonresonant fundamental system at zero. -/
@[dlmf 16.8.E6]
theorem generalizedFrobeniusZero_fundamental {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (hpq : p ≤ q
    + 1)
    (hb : ∀ j, ∀ n : ℤ, b j ≠ n)
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, b i - b j ≠ n) :
    GeneralizedFundamentalSystem (parametersOfFin a) (parametersOfFin b) generalizedFrobeniusDomain
        (generalizedFrobeniusZero a b) := by
  sorry

/-- All resonant cases admit logarithmic Frobenius series, with analytic power series and logs
through order q. -/
theorem generalizedFrobeniusZero_resonant {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (hpq : p ≤ q +
    1)
    (hb : LowerParametersRegular (parametersOfFin b)) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : Fin (q + 1) → ℂ → ℂ,
      GeneralizedFundamentalSystem (parametersOfFin a) (parametersOfFin b)
        (Complex.slitPlane ∩ Metric.ball 0 r) F ∧
      ∃ A : Fin (q + 1) → Fin (q + 1) → Fin (q + 1) → ℂ → ℂ,
        (∀ i j k, AnalyticOnNhd ℂ (A i j k) (Metric.ball 0 r)) ∧
        ∀ i z, z ∈ Complex.slitPlane ∩ Metric.ball 0 r →
          F i z = ∑ j, ∑ k, z ^ generalizedFrobeniusRoot b j *
            Complex.log z ^ k.val * A i j k z := by
  sorry

/-- The nonresonant infinity solutions form a fundamental system in their principal exterior domain.
-/
@[dlmf 16.8.E7]
theorem generalizedFrobeniusInfinity_fundamental {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, a i - a j ≠ n) :
    GeneralizedFundamentalSystem (parametersOfFin a) (parametersOfFin b)
      {z : ℂ | 1 < ‖z‖ ∧ -z ∈ Complex.slitPlane}
      (fun j z => generalizedFrobeniusInfinityLog a b j (Complex.log (-z))) := by
  sorry

/-- The connection formula on both correlated closed log(-z) cut sides. -/
@[dlmf 16.8.E8]
theorem generalizedHypergeometric_infinity_connection {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, a i - a j ≠ n)
    {w : ℂ} (hw : |w.im| ≤ Real.pi) (hz : -Complex.exp w ≠ 1) :
    generalizedHGNegativeLog (parametersOfFin a) (parametersOfFin b) w =
      ∑ j, generalizedInfinityConnectionCoeff a b j * generalizedFrobeniusInfinityLog a b j w := by
  sorry

/-- The convergent displaced-center expansion with correlated principal branches and all regularized
finite inner polynomials. -/
@[dlmf 16.8.E9]
theorem generalizedHypergeometric_centered_infinity_connection {q : ℕ} (a : Fin (q + 1) → ℂ)
    (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
        (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, a i - a j ≠ n)
    (z₀ : ℂ) {z : ℂ} (hz : z ∈ generalizedCenteredInfinityDomain z₀) :
    ∃ v : Fin (q + 1) → ℂ,
      (∀ j, HasSum (generalizedCenteredInfinityTerm a b z₀ z j) (v j)) ∧
      gammaProduct (parametersOfFin a) *
          regularizedGeneralizedHypergeometric (parametersOfFin a) (parametersOfFin b) z =
        ∑ j, (z₀ - z) ^ (-a j) * v j := by
  sorry

/-- Resonant infinity exponents admit a fundamental system with power series in 1/z
and logarithms of degree at most q, without integer-difference exclusions. -/
theorem generalizedFrobeniusInfinity_resonant {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (hb : LowerParametersRegular (parametersOfFin b)) :
    ∃ R : ℝ, 1 < R ∧ ∃ F : Fin (q + 1) → ℂ → ℂ,
      GeneralizedFundamentalSystem (parametersOfFin a) (parametersOfFin b)
        {z : ℂ | R < ‖z‖ ∧ -z ∈ Complex.slitPlane} F ∧
      ∃ A : Fin (q + 1) → Fin (q + 1) → Fin (q + 1) → ℂ → ℂ,
        (∀ i j k, AnalyticOnNhd ℂ (A i j k) (Metric.ball 0 (1 / R))) ∧
        ∀ i z, R < ‖z‖ → -z ∈ Complex.slitPlane →
          F i z = ∑ j, ∑ k, (-z) ^ (-a j) *
            Complex.log (-z) ^ k.val * A i j k z⁻¹ := by
  sorry

end DLMF.Hypergeometric
