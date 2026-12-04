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

/-!
# Differential operators of the `ₚF_q` equation

The normalized equation, the theta-operator coefficients, the Frobenius solutions, and the
`θ`-form and expanded forms of the differential equation of `ₚF_q` (DLMF 16.8.1–16.8.7).

## Main definitions

* `generalizedNormalizedODE`, `generalizedD`: the normalized differential equation and the
  differentiation operator, DLMF 16.8.1–16.8.2 (`θ` is the existing `eulerTheta`).
* `generalizedODEAlpha`, `generalizedODEBeta`, `generalizedODECoeff`, `generalizedODEOrder`: the
  expanded equation.
* `GeneralizedODESolution`, `GeneralizedFundamentalSystem`: solutions and fundamental systems.
* `generalizedFrobeniusZero`, `generalizedFrobeniusInfinityLog`: Frobenius solutions at `0` and `∞`,
  DLMF 16.8.6–16.8.7.

## Main results

* `generalizedHypergeometric_theta_ode`: the `θ`-equation on the principal analytic domain, DLMF
  16.8.3 (`generalizedHypergeometric_theta_ode'` without the regularity hypothesis).
* `generalizedHypergeometric_expanded_ode_entire`,
  `generalizedHypergeometric_expanded_ode_balanced`: the expanded equations, DLMF 16.8.4–16.8.5
  (`generalizedHypergeometric_expanded_ode_balanced'` without the regularity hypothesis).

## Implementation notes

Stirling numbers convert `θ`-polynomials to ordinary derivative coefficients.

-/

public section
open Complex Filter Set Finset Polynomial
open scoped Topology Real fwdDiff
noncomputable section
namespace DLMF.Hypergeometric

/-- Normalized scalar ODE value (16.8.1). -/
@[expose,
  dlmf 16.8.E1]
def generalizedNormalizedODE {n : ℕ} (c : Fin n → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.linearODEValue c f z

/-- Differentiation operator; theta itself is the existing `eulerTheta` (16.8.2). -/
@[expose,
  dlmf 16.8.E2]
def generalizedD (f : ℂ → ℂ) : ℂ → ℂ := deriv f

/-- Upper-parameter theta polynomial. -/
@[expose]
def generalizedThetaA (a : Multiset ℂ) : Polynomial ℂ := (a.map fun x => X + C x).prod

/-- Lower-parameter theta polynomial. -/
@[expose]
def generalizedThetaB (b : Multiset ℂ) : Polynomial ℂ := X * (b.map fun x => X + C (x - 1)).prod

/-- Ordinary derivative coefficient of a theta polynomial, with the power of z removed. -/
@[expose]
def generalizedThetaDCoeff (P : Polynomial ℂ) (j : ℕ) : ℂ :=
  ∑ k ∈ range (P.natDegree + 1), P.coeff k * (Nat.stirlingSecond k j : ℂ)

/-- The alpha constants in the expanded equation. -/
@[expose]
def generalizedODEAlpha (a : Multiset ℂ) (j : ℕ) : ℂ := -generalizedThetaDCoeff (generalizedThetaA
    a) j

/-- The beta constants in the expanded equation. -/
@[expose]
def generalizedODEBeta (b : Multiset ℂ) (j : ℕ) : ℂ := generalizedThetaDCoeff (generalizedThetaB
    b) j

/-- Nominal order of the full generalized hypergeometric operator. -/
@[expose]
def generalizedODEOrder (a b : Multiset ℂ) : ℕ := max a.card (b.card + 1)

/-- Normalized derivative coefficients of the generalized hypergeometric operator. -/
@[expose]
def generalizedODECoeff (a b : Multiset ℂ) (j : Fin (generalizedODEOrder a b)) (z : ℂ) : ℂ :=
  (generalizedThetaDCoeff (generalizedThetaB b) j.val * z ^ j.val -
    generalizedThetaDCoeff (generalizedThetaA a) j.val * z ^ (j.val + 1)) /
  (generalizedThetaDCoeff (generalizedThetaB b) (generalizedODEOrder a b) * z ^ generalizedODEOrder
      a b -
    generalizedThetaDCoeff (generalizedThetaA a) (generalizedODEOrder a
        b) * z ^ (generalizedODEOrder a b + 1))

/-- Vanishing of the generalized hypergeometric theta operator. -/
@[expose]
def GeneralizedODESolution (a b : Multiset ℂ) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  thetaPoly (generalizedThetaB b) f z = z * thetaPoly (generalizedThetaA a) f z

/-- A fundamental system on an open domain, expressed by independence and full span. -/
@[expose]
def GeneralizedFundamentalSystem {n : ℕ} (a b : Multiset ℂ) (D : Set ℂ)
    (F : Fin n → ℂ → ℂ) : Prop :=
  (∀ i, AnalyticOnNhd ℂ (F i) D ∧ ∀ z ∈ D, GeneralizedODESolution a b (F i) z) ∧
  LinearIndependent ℂ (fun i => fun z : D => F i z) ∧
  ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f D → (∀ z ∈ D, GeneralizedODESolution a b f z) →
    ∃ c : Fin n → ℂ, ∀ z ∈ D, f z = ∑ i, c i * F i z

/-- The common principal zero-to-one slit domain for Frobenius solutions at zero. -/
@[expose]
def generalizedFrobeniusDomain : Set ℂ := Complex.slitPlane ∩ cutPlane

/-- The q+1 Frobenius exponents at zero. -/
@[expose]
def generalizedFrobeniusRoot {q : ℕ} (b : Fin q → ℂ) : Fin (q + 1) → ℂ :=
  Fin.cases 0 (fun j => 1 - b j)

/-- The nonresonant Frobenius solutions at zero (16.8.6). -/
@[expose,
  dlmf 16.8.E6]
def generalizedFrobeniusZero {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (i : Fin (q + 1)) (z : ℂ) : ℂ := by
  classical
  exact Fin.cases (generalizedHypergeometric (parametersOfFin a) (parametersOfFin b) z)
    (fun j => z ^ (1 - b j) *
      generalizedHypergeometric (shiftParameters (parametersOfFin a) (1 - b j))
        ((2 - b j) ::ₘ shiftParameters ((parametersOfFin b).erase (b j)) (1 - b j)) z) i

/-- A closed log(-z) sheet: the upper edge corresponds to the lower z-cut value. -/
@[expose]
def generalizedHGNegativeLog (a b : Multiset ℂ) (w : ℂ) : ℂ := by
  classical
  exact if w.im = Real.pi then generalizedHypergeometricLower a b (-Complex.exp w)
    else generalizedHypergeometric a b (-Complex.exp w)

/-- The nonresonant infinity solutions with an explicit log(-z) sheet (16.8.7). -/
@[expose,
  dlmf 16.8.E7]
def generalizedFrobeniusInfinityLog {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (j : Fin (q + 1)) (w : ℂ) : ℂ := by
  classical
  exact Complex.exp (-a j * w) *
    generalizedHGNegativeLog ((a j) ::ₘ (parametersOfFin b).map (fun x => 1 + a j - x))
      (((parametersOfFin a).erase (a j)).map (fun x => 1 + a j - x)) (-w)

/-- Connection coefficient to the jth infinity solution. -/
@[expose]
def generalizedInfinityConnectionCoeff {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (j : Fin (q + 1)) : ℂ :=
  (∏ k ∈ univ.erase j, Gamma (a k - a j)) * gammaProduct (parametersOfFin b) /
    ((∏ k ∈ univ.erase j, Gamma (a k)) * gammaProduct (shiftParameters (parametersOfFin b) (-a j)))

/-- Principal component for the displaced-center infinity expansion. -/
@[expose]
def generalizedCenteredInfinityDomain (z₀ : ℂ) : Set ℂ :=
  let R := max ‖z₀‖ ‖z₀ - 1‖
  connectedComponentIn {z : ℂ | R < ‖z - z₀‖ ∧ z₀ - z ∈ Complex.slitPlane ∧ z ∈ cutPlane}
    (z₀ - (R + 1))

/-- The nth inner coefficient of the displaced-center expansion, regularized before
multiplication to preserve the shifted exceptional lower parameters. -/
@[expose]
def generalizedCenteredInfinityTerm {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (z₀ z : ℂ) (j : Fin (q + 1)) (n : ℕ) : ℂ :=
  Gamma (a j + n) / n.factorial * (∏ k ∈ univ.erase j, Gamma (a k - a j - n)) *
    (∑ k ∈ range (n + 1),
      Complex.regularizedHGFunCoeff (shiftParameters (parametersOfFin a) (-a j - n))
        (shiftParameters (parametersOfFin b) (-a j - n)) k * z₀ ^ k) * (z - z₀) ^ (-(n : ℤ))

/-- Derivative of an iterated derivative of a smooth function. -/
private lemma hasDerivAt_iteratedDeriv_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℂ ⊤ f)
    (j : ℕ) (w : ℂ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f w) w := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)) w).hasDerivAt

/-- Powers of theta in ordinary derivatives: `θ^k f = Σ S(k,j) z^j f^(j)` (Stirling numbers of the
second kind). -/
private lemma eulerTheta_iterate_eq_sum_stirlingSecond {f : ℂ → ℂ} (hf : ContDiff ℂ ⊤ f) (k : ℕ) :
    ∀ M, k ≤ M → ∀ z, (eulerTheta^[k] f) z =
      ∑ j ∈ range (M + 1), (Nat.stirlingSecond k j : ℂ) * z ^ j * iteratedDeriv j f z := by
  induction k with
  | zero =>
    intro M _ z
    rw [sum_range_succ']
    rw [sum_eq_zero (fun j _ => by simp [Nat.stirlingSecond_zero_succ])]
    simp
  | succ k ih =>
    intro M hM z
    have hfun : eulerTheta^[k] f = fun w =>
        ∑ j ∈ range (M + 1), (Nat.stirlingSecond k j : ℂ) * w ^ j * iteratedDeriv j f w :=
      funext (ih M (by omega))
    rw [Function.iterate_succ_apply', hfun, eulerTheta]
    have hd : HasDerivAt (fun w => ∑ j ∈ range (M + 1),
        (Nat.stirlingSecond k j : ℂ) * w ^ j * iteratedDeriv j f w)
        (∑ j ∈ range (M + 1), (Nat.stirlingSecond k j : ℂ) *
          ((j : ℂ) * z ^ (j - 1) * iteratedDeriv j f z + z ^ j * iteratedDeriv (j + 1) f z)) z := by
      apply HasDerivAt.fun_sum
      intro j _
      have := ((hasDerivAt_pow j z).mul (hasDerivAt_iteratedDeriv_of_contDiff hf j z)).const_mul
        (Nat.stirlingSecond k j : ℂ)
      simpa [mul_assoc] using this
    rw [hd.deriv, mul_sum]
    have hsplit : ∀ j ∈ range (M + 1), z * ((Nat.stirlingSecond k j : ℂ) *
        ((j : ℂ) * z ^ (j - 1) * iteratedDeriv j f z + z ^ j * iteratedDeriv (j + 1) f z)) =
        (Nat.stirlingSecond k j : ℂ) * j * z ^ j * iteratedDeriv j f z +
          (Nat.stirlingSecond k j : ℂ) * z ^ (j + 1) * iteratedDeriv (j + 1) f z := by
      intro j _
      rcases j with _ | j
      · simp; ring
      · simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [sum_congr rfl hsplit, sum_add_distrib]
    rw [sum_range_succ' (fun j => (Nat.stirlingSecond k j : ℂ) * j * z ^ j * iteratedDeriv j f z),
      sum_range_succ (fun j => (Nat.stirlingSecond k j : ℂ) * z ^ (j + 1) *
        iteratedDeriv (j + 1) f z),
      sum_range_succ' (fun j => (Nat.stirlingSecond (k + 1) j : ℂ) * z ^ j * iteratedDeriv j f z)]
    rw [Nat.stirlingSecond_eq_zero_of_lt (show k < M by omega), Nat.stirlingSecond_succ_zero]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.stirlingSecond_succ_succ]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    push_cast
    ring

/-- A theta polynomial expanded in ordinary derivatives with `generalizedThetaDCoeff`. -/
private lemma thetaPoly_eq_sum_iteratedDeriv {f : ℂ → ℂ} (hf : ContDiff ℂ ⊤ f) (P : ℂ[X]) {M : ℕ}
    (hM : P.natDegree ≤ M) (z : ℂ) :
    thetaPoly P f z = ∑ j ∈ range (M +
        1), generalizedThetaDCoeff P j * z ^ j * iteratedDeriv j f z := by
  unfold thetaPoly generalizedThetaDCoeff
  rw [sum_congr rfl fun k hk => by
    rw [eulerTheta_iterate_eq_sum_stirlingSecond hf k M
      (by have := Finset.mem_range.mp hk; omega) z, mul_sum]]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro k _
  ring

/-- Iterated theta commutes with constant multiples. -/
private lemma eulerTheta_iterate_const_mul (c : ℂ) (F : ℂ → ℂ) (k : ℕ) :
    (eulerTheta^[k] fun z => c * F z) = fun z => c * (eulerTheta^[k] F) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext z
    simp only [eulerTheta, deriv_const_mul_field]
    ring

/-- Theta polynomials commute with constant multiples. -/
private lemma thetaPoly_const_mul (c : ℂ) (F : ℂ → ℂ) (P : ℂ[X]) (z : ℂ) :
    thetaPoly P (fun z => c * F z) z = c * thetaPoly P F z := by
  unfold thetaPoly
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [eulerTheta_iterate_const_mul]
  ring

/-- Degree of the upper theta polynomial. -/
lemma generalizedThetaA_natDegree (c : Multiset ℂ) : (generalizedThetaA
    c).natDegree = c.card := by
  unfold generalizedThetaA
  rw [Polynomial.natDegree_multiset_prod_of_monic]
  · simp only [Multiset.map_map, Function.comp_def, Polynomial.natDegree_X_add_C,
      Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
  · intro P hP
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hP
    exact Polynomial.monic_X_add_C x

/-- The upper theta polynomial is monic. -/
lemma generalizedThetaA_monic (c : Multiset ℂ) : (generalizedThetaA c).Monic := by
  unfold generalizedThetaA
  apply Polynomial.monic_multiset_prod_of_monic
  intro x _
  exact Polynomial.monic_X_add_C x

/-- The lower theta polynomial as an upper one with an added zero parameter. -/
lemma generalizedThetaB_eq_generalizedThetaA (b : Multiset ℂ) :
    generalizedThetaB b = generalizedThetaA ((0 : ℂ) ::ₘ b.map (fun x => x - 1)) := by
  simp only [generalizedThetaB, generalizedThetaA, Multiset.map_cons, Multiset.prod_cons,
    Polynomial.C_0, add_zero, Multiset.map_map, Function.comp_def]

/-- The top derivative coefficient of a monic theta polynomial is one. -/
lemma generalizedThetaDCoeff_natDegree_of_monic (P : ℂ[X]) (hP : P.Monic) :
    generalizedThetaDCoeff P P.natDegree = 1 := by
  unfold generalizedThetaDCoeff
  rw [sum_range_succ, sum_eq_zero (fun k hk => by
    rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hk)]; simp)]
  rw [Nat.stirlingSecond_self, hP.coeff_natDegree]; simp

/-- Derivative coefficients above the degree vanish. -/
lemma generalizedThetaDCoeff_eq_zero_of_natDegree_lt (P : ℂ[X]) {j : ℕ} (hj : P.natDegree <
    j) :
    generalizedThetaDCoeff P j = 0 := by
  unfold generalizedThetaDCoeff
  exact sum_eq_zero (fun k hk => by
    rw [Nat.stirlingSecond_eq_zero_of_lt (by have := Finset.mem_range.mp hk; omega)]; simp)

/-- The zeroth derivative coefficient of the lower theta polynomial vanishes. -/
private lemma generalizedThetaDCoeff_generalizedThetaB_zero (b : Multiset
    ℂ) : generalizedThetaDCoeff
    (generalizedThetaB b) 0 = 0 := by
  unfold generalizedThetaDCoeff
  rw [sum_range_succ']
  rw [sum_eq_zero (fun k _ => by rw [Nat.stirlingSecond_succ_zero]; simp)]
  simp [generalizedThetaB]

/-- For p≤q the principal function is the Gamma-normalized native series. -/
private lemma generalizedHypergeometric_eq_gammaProduct_mul_of_card_le {a b : Multiset ℂ}
    (h : a.card ≤ b.card) :
    generalizedHypergeometric a b = fun z => gammaProduct b * Complex.regularizedHGFun a b z := by
  have hne : a.card ≠ b.card + 1 := by omega
  funext z
  unfold generalizedHypergeometric regularizedGeneralizedHypergeometric
  simp only [ite_eq_right hne]

/-- For p≤q the theta equation holds at every complex point. -/
private lemma generalizedODESolution_generalizedHypergeometric_of_card_le {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (z : ℂ) :
    GeneralizedODESolution a b (generalizedHypergeometric a b) z := by
  unfold GeneralizedODESolution
  rw [generalizedHypergeometric_eq_gammaProduct_mul_of_card_le h, thetaPoly_const_mul,
      thetaPoly_const_mul]
  have := regularizedHGFun_ode_of_card_le h z
  simp only [generalizedThetaA, generalizedThetaB]
  rw [this]; ring

/-- Iterated theta depends only on the germ. -/
private lemma eulerTheta_iterate_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (k : ℕ) :
    eulerTheta^[k] f =ᶠ[𝓝 z] eulerTheta^[k] g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    filter_upwards [ih.deriv] with w hw
    simp only [eulerTheta, hw]

/-- Theta polynomials depend only on the germ. -/
private lemma thetaPoly_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (P : ℂ[X]) :
    thetaPoly P f z = thetaPoly P g z := by
  unfold thetaPoly
  exact sum_congr rfl fun k _ => by rw [(eulerTheta_iterate_congr h k).eq_of_nhds]

/-- Iterated theta preserves analyticity on an open set. -/
private lemma analyticOnNhd_eulerTheta_iterate {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (k : ℕ) : AnalyticOnNhd ℂ (eulerTheta^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact analyticOnNhd_id.mul ih.deriv

/-- Theta polynomials preserve analyticity on an open set. -/
private lemma analyticOnNhd_thetaPoly {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (P : ℂ[X]) : AnalyticOnNhd ℂ (thetaPoly P f) U := by
  have : thetaPoly P f = fun z => ∑ k ∈ range (P.natDegree + 1),
      P.coeff k * (eulerTheta^[k] f) z := rfl
  rw [this]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ =>
    analyticOnNhd_const.mul (analyticOnNhd_eulerTheta_iterate hf k)

/-- The theta equation for the regularized principal function on its analytic domain. -/
private lemma regularizedGeneralizedHypergeometric_theta_ode (a b : Multiset ℂ)
    (h : a.card ≤ b.card + 1 ∨ IsTerminating a) {z : ℂ} (hz : z ∈ generalizedAnalyticDomain a b) :
    thetaPoly (generalizedThetaB b) (regularizedGeneralizedHypergeometric a b) z =
      z * thetaPoly (generalizedThetaA a) (regularizedGeneralizedHypergeometric a b) z := by
  by_cases hT : IsTerminating a
  · have heq : regularizedGeneralizedHypergeometric a b = Complex.regularizedHGFun a b :=
      funext (regularizedGeneralizedHypergeometric_eq_series_of_terminates hT)
    rw [heq]
    obtain ⟨x, hx, m, hxm⟩ := hT
    have hr := Complex.radius_regularizedHGFunSeries_eq_top_of_finite (b := b) hx hxm
    exact regularizedHGFun_ode a b (by rw [hr]; simp) (by rw [hr]; simp)
  · by_cases hc : a.card ≤ b.card
    · have hne : a.card ≠ b.card + 1 := by omega
      have heq : regularizedGeneralizedHypergeometric a b = Complex.regularizedHGFun a b := by
        funext w
        unfold regularizedGeneralizedHypergeometric
        simp only [ite_eq_right hne]
      rw [heq]
      exact regularizedHGFun_ode_of_card_le hc z
    · have hc' : a.card = b.card + 1 := by
        rcases h with h | h
        · omega
        · exact absurd h hT
      have hzc : z ∈ cutPlane := by
        unfold generalizedAnalyticDomain at hz
        rwa [ite_eq_right (by tauto)] at hz
      have hA := analyticOnNhd_regularizedGeneralizedHypergeometric hc'
      refine eqOn_cutPlane_of_eqOn_disk
          (f := thetaPoly (generalizedThetaB b) (regularizedGeneralizedHypergeometric a b))
        (g := fun z => z * thetaPoly (generalizedThetaA a) (regularizedGeneralizedHypergeometric a
            b) z)
        (analyticOnNhd_thetaPoly hA _) (analyticOnNhd_id.mul (analyticOnNhd_thetaPoly hA _))
        (fun w hw => ?_) hzc
      have hev : regularizedGeneralizedHypergeometric a b =ᶠ[𝓝 w] Complex.regularizedHGFun a b := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw)] with v hv
        exact regularizedGeneralizedHypergeometric_eq_series (by simpa using hv)
      rw [thetaPoly_congr hev, thetaPoly_congr hev]
      exact regularizedHGFun_ode_of_card_eq_add_one hc' hw

/-- The theta equation on the principal analytic domain, without the regularity hypothesis on
the lower parameters; stronger than DLMF, which assumes regular lower parameters. -/
@[dlmf 16.8.E3]
theorem generalizedHypergeometric_theta_ode' (a b : Multiset ℂ)
    (h : a.card ≤ b.card + 1 ∨ IsTerminating a) {z : ℂ} (hz : z ∈ generalizedAnalyticDomain a b) :
    GeneralizedODESolution a b (generalizedHypergeometric a b) z := by
  unfold GeneralizedODESolution
  have hgen : generalizedHypergeometric a b = fun z => gammaProduct b *
      regularizedGeneralizedHypergeometric a b z := rfl
  rw [hgen, thetaPoly_const_mul, thetaPoly_const_mul,
      regularizedGeneralizedHypergeometric_theta_ode a b h hz]
  ring

/-- The proved theta equation continued throughout the ordinary principal analytic domain. -/
@[dlmf 16.8.E3]
theorem generalizedHypergeometric_theta_ode (a b : Multiset ℂ) (_hb : LowerParametersRegular b)
    (h : a.card ≤ b.card + 1 ∨ IsTerminating a) {z : ℂ} (hz : z ∈ generalizedAnalyticDomain a b) :
    GeneralizedODESolution a b (generalizedHypergeometric a b) z :=
  generalizedHypergeometric_theta_ode' a b h hz

/-- The full expanded equation for p≤q with the explicit alpha and beta constants. -/
@[dlmf 16.8.E4]
theorem generalizedHypergeometric_expanded_ode_entire (a b : Multiset ℂ)
    (h : a.card ≤ b.card) (z : ℂ) :
    z ^ b.card * iteratedDeriv (b.card + 1) (generalizedHypergeometric a b) z +
      (∑ j ∈ Finset.Icc 1 b.card, z ^ (j - 1) *
        (generalizedODEAlpha a j * z + generalizedODEBeta b j) *
            iteratedDeriv j (generalizedHypergeometric a b) z) +
      generalizedODEAlpha a 0 * generalizedHypergeometric a b z = 0 := by
  set f := generalizedHypergeometric a b with hfdef
  set q := b.card
  have hf : ContDiff ℂ ⊤ f := (generalizedHypergeometric_entire h).contDiff
  have hc : ∀ j, Continuous (iteratedDeriv j f) := fun j => hf.continuous_iteratedDeriv j
    le_top
  have hBdeg : (generalizedThetaB b).natDegree = q + 1 := by
    rw [generalizedThetaB_eq_generalizedThetaA, generalizedThetaA_natDegree]; simp [q]
  have hAdeg : (generalizedThetaA a).natDegree = a.card := generalizedThetaA_natDegree a
  have hβtop : generalizedODEBeta b (q + 1) = 1 := by
    rw [generalizedODEBeta, ← hBdeg]
    exact generalizedThetaDCoeff_natDegree_of_monic _
        (by rw [generalizedThetaB_eq_generalizedThetaA]; exact generalizedThetaA_monic _)
  have hαtop : generalizedODEAlpha a (q + 1) = 0 := by
    rw [generalizedODEAlpha, generalizedThetaDCoeff_eq_zero_of_natDegree_lt _
        (by rw [hAdeg]; omega), neg_zero]
  have hβ0 : generalizedODEBeta b 0 = 0 := generalizedThetaDCoeff_generalizedThetaB_zero b
  set T : ℂ → ℂ := fun z => z ^ q * iteratedDeriv (q + 1) f z +
      (∑ j ∈ Finset.Icc 1 q, z ^ (j - 1) *
        (generalizedODEAlpha a j * z + generalizedODEBeta b j) * iteratedDeriv j f z) +
      generalizedODEAlpha a 0 * f z with hT
  have hzT : ∀ z, z * T z = 0 := by
    intro z
    have hode := generalizedODESolution_generalizedHypergeometric_of_card_le h z
    unfold GeneralizedODESolution at hode
    rw [thetaPoly_eq_sum_iteratedDeriv hf _ (M := q + 1) hBdeg.le,
      thetaPoly_eq_sum_iteratedDeriv hf _ (M := q + 1) (by rw [hAdeg]; omega)] at hode
    have hE : ∑ j ∈ range (q + 1 + 1), (generalizedODEBeta b j * z ^ j + generalizedODEAlpha a j * z
        ^ (j + 1)) *
        iteratedDeriv j f z = 0 := by
      simp only [generalizedODEBeta, generalizedODEAlpha]
      rw [← sub_eq_zero] at hode
      rw [← hode, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [← hE, sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega),
      Finset.Ico_add_one_right_eq_Icc]
    simp only [hT, hβtop, hαtop, hβ0, pow_zero]
    rw [mul_add, mul_add, mul_sum]
    have hmid : ∀ j ∈ Finset.Icc 1 q, z * (z ^ (j - 1) * (generalizedODEAlpha a j * z +
        generalizedODEBeta b j) *
        iteratedDeriv j f z) = (generalizedODEBeta b j * z ^ j + generalizedODEAlpha a j * z ^ (j +
            1)) *
          iteratedDeriv j f z := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [sum_congr rfl hmid, iteratedDeriv_zero, zero_add]
    ring
  by_cases hz : z = 0
  · have hTc : Continuous T := by
      simp only [hT]
      have := hc
      fun_prop
    have hlim : Tendsto T (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact ((mul_eq_zero.mp (hzT w)).resolve_left hw).symm
    have h0 := tendsto_nhds_unique ((hTc.tendsto 0).mono_left nhdsWithin_le_nhds) hlim
    rw [hz]; exact h0
  · exact (mul_eq_zero.mp (hzT z)).resolve_left hz

/-- Derivative of an iterated derivative of a function analytic on an open set. -/
private lemma hasDerivAt_iteratedDeriv_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (j : ℕ) {w : ℂ} (hw : w ∈ U) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f w) w := by
  rw [iteratedDeriv_succ, iteratedDeriv_eq_iterate]
  exact ((hf.iterated_deriv j) w hw).differentiableAt.hasDerivAt

/-- The local form of `eulerTheta_iterate_eq_sum_stirlingSecond` on an open set. -/
private lemma eulerTheta_iterate_eq_sum_stirlingSecond_on {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (k : ℕ) :
    ∀ M, k ≤ M → ∀ z ∈ U, (eulerTheta^[k] f) z =
      ∑ j ∈ range (M + 1), (Nat.stirlingSecond k j : ℂ) * z ^ j * iteratedDeriv j f z := by
  induction k with
  | zero =>
    intro M _ z _
    rw [sum_range_succ']
    rw [sum_eq_zero (fun j _ => by simp [Nat.stirlingSecond_zero_succ])]
    simp
  | succ k ih =>
    intro M hM z hz
    have hev : eulerTheta^[k] f =ᶠ[𝓝 z] fun w =>
        ∑ j ∈ range (M + 1), (Nat.stirlingSecond k j : ℂ) * w ^ j * iteratedDeriv j f w := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih M (by omega) w hw
    rw [Function.iterate_succ_apply', eulerTheta, hev.deriv_eq]
    have hd : HasDerivAt (fun w => ∑ j ∈ range (M + 1),
        (Nat.stirlingSecond k j : ℂ) * w ^ j * iteratedDeriv j f w)
        (∑ j ∈ range (M + 1), (Nat.stirlingSecond k j : ℂ) *
          ((j : ℂ) * z ^ (j - 1) * iteratedDeriv j f z + z ^ j * iteratedDeriv (j + 1) f z)) z := by
      apply HasDerivAt.fun_sum
      intro j _
      have := ((hasDerivAt_pow j z).mul
        (hasDerivAt_iteratedDeriv_of_analyticOnNhd hf j hz)).const_mul
        (Nat.stirlingSecond k j : ℂ)
      simpa [mul_assoc] using this
    rw [hd.deriv, mul_sum]
    have hsplit : ∀ j ∈ range (M + 1), z * ((Nat.stirlingSecond k j : ℂ) *
        ((j : ℂ) * z ^ (j - 1) * iteratedDeriv j f z + z ^ j * iteratedDeriv (j + 1) f z)) =
        (Nat.stirlingSecond k j : ℂ) * j * z ^ j * iteratedDeriv j f z +
          (Nat.stirlingSecond k j : ℂ) * z ^ (j + 1) * iteratedDeriv (j + 1) f z := by
      intro j _
      rcases j with _ | j
      · simp; ring
      · simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [sum_congr rfl hsplit, sum_add_distrib]
    rw [sum_range_succ' (fun j => (Nat.stirlingSecond k j : ℂ) * j * z ^ j * iteratedDeriv j f z),
      sum_range_succ (fun j => (Nat.stirlingSecond k j : ℂ) * z ^ (j + 1) *
        iteratedDeriv (j + 1) f z),
      sum_range_succ' (fun j => (Nat.stirlingSecond (k + 1) j : ℂ) * z ^ j * iteratedDeriv j f z)]
    rw [Nat.stirlingSecond_eq_zero_of_lt (show k < M by omega), Nat.stirlingSecond_succ_zero]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.stirlingSecond_succ_succ]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    push_cast
    ring

/-- The local form of `thetaPoly_eq_sum_iteratedDeriv` on an open set. -/
lemma thetaPoly_eq_sum_iteratedDeriv_on {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (P : ℂ[X]) {M : ℕ} (hM : P.natDegree ≤ M) {z : ℂ} (hz : z ∈ U) :
    thetaPoly P f z = ∑ j ∈ range (M +
        1), generalizedThetaDCoeff P j * z ^ j * iteratedDeriv j f z := by
  unfold thetaPoly generalizedThetaDCoeff
  rw [sum_congr rfl fun k hk => by
    rw [eulerTheta_iterate_eq_sum_stirlingSecond_on hU hf k M
      (by have := Finset.mem_range.mp hk; omega) z hz, mul_sum]]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro k _
  ring

/-- The full expanded equation for p=q+1, without the regularity hypothesis on the lower
parameters; stronger than DLMF, which assumes regular lower parameters. -/
@[dlmf 16.8.E5]
theorem generalizedHypergeometric_expanded_ode_balanced' (a b : Multiset ℂ)
    (h : a.card = b.card + 1)
    {z : ℂ} (hz : z ∈ cutPlane) :
    z ^ b.card * (1 - z) * iteratedDeriv (b.card + 1) (generalizedHypergeometric a b) z +
      (∑ j ∈ Finset.Icc 1 b.card, z ^ (j - 1) *
        (generalizedODEAlpha a j * z + generalizedODEBeta b j) *
            iteratedDeriv j (generalizedHypergeometric a b) z) +
      generalizedODEAlpha a 0 * generalizedHypergeometric a b z = 0 := by
  set f := generalizedHypergeometric a b with hfdef
  set q := b.card
  have hf : AnalyticOnNhd ℂ f cutPlane :=
    analyticOnNhd_const.mul (analyticOnNhd_regularizedGeneralizedHypergeometric h)
  have hdom : cutPlane ⊆ generalizedAnalyticDomain a b := by
    intro w hw
    unfold generalizedAnalyticDomain
    split_ifs
    · exact mem_univ w
    · exact hw
  have hBdeg : (generalizedThetaB b).natDegree = q + 1 := by
    rw [generalizedThetaB_eq_generalizedThetaA, generalizedThetaA_natDegree]; simp [q]
  have hAdeg : (generalizedThetaA a).natDegree = q + 1 := by rw [generalizedThetaA_natDegree, h]
  have hβtop : generalizedODEBeta b (q + 1) = 1 := by
    rw [generalizedODEBeta, ← hBdeg]
    exact generalizedThetaDCoeff_natDegree_of_monic _
        (by rw [generalizedThetaB_eq_generalizedThetaA]; exact generalizedThetaA_monic _)
  have hαtop : generalizedODEAlpha a (q + 1) = -1 := by
    rw [generalizedODEAlpha, ← hAdeg, generalizedThetaDCoeff_natDegree_of_monic _
        (generalizedThetaA_monic a)]
  have hβ0 : generalizedODEBeta b 0 = 0 := generalizedThetaDCoeff_generalizedThetaB_zero b
  set T : ℂ → ℂ := fun z => z ^ q * (1 - z) * iteratedDeriv (q + 1) f z +
      (∑ j ∈ Finset.Icc 1 q, z ^ (j - 1) *
        (generalizedODEAlpha a j * z + generalizedODEBeta b j) * iteratedDeriv j f z) +
      generalizedODEAlpha a 0 * f z with hT
  have hzT : ∀ z ∈ cutPlane, z * T z = 0 := by
    intro z hz
    have hode := generalizedHypergeometric_theta_ode' a b (Or.inl h.le) (hdom hz)
    unfold GeneralizedODESolution at hode
    rw [thetaPoly_eq_sum_iteratedDeriv_on isOpen_cutPlane hf _ (M := q + 1) hBdeg.le hz,
      thetaPoly_eq_sum_iteratedDeriv_on isOpen_cutPlane hf _ (M := q + 1) hAdeg.le hz] at hode
    have hE : ∑ j ∈ range (q + 1 + 1), (generalizedODEBeta b j * z ^ j + generalizedODEAlpha a j * z
        ^ (j + 1)) *
        iteratedDeriv j f z = 0 := by
      simp only [generalizedODEBeta, generalizedODEAlpha]
      rw [← sub_eq_zero] at hode
      rw [← hode, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [← hE, sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega),
      Finset.Ico_add_one_right_eq_Icc]
    simp only [hT, hβtop, hαtop, hβ0, pow_zero]
    rw [mul_add, mul_add, mul_sum]
    have hmid : ∀ j ∈ Finset.Icc 1 q, z * (z ^ (j - 1) * (generalizedODEAlpha a j * z +
        generalizedODEBeta b j) *
        iteratedDeriv j f z) = (generalizedODEBeta b j * z ^ j + generalizedODEAlpha a j * z ^ (j +
            1)) *
          iteratedDeriv j f z := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [sum_congr rfl hmid, iteratedDeriv_zero, zero_add]
    ring
  by_cases hz0 : z = 0
  · have hTc : ContinuousAt T 0 := by
      have hc : ∀ j, ContinuousAt (iteratedDeriv j f) 0 := fun j => by
        rw [iteratedDeriv_eq_iterate]
        exact ((hf.iterated_deriv j) 0 zero_mem_cutPlane).continuousAt
      simp only [hT]
      have h1 := hc (q + 1)
      have h2 : ContinuousAt f 0 := (hf 0 zero_mem_cutPlane).continuousAt
      refine ((((continuousAt_id.pow q).mul (continuousAt_const.sub continuousAt_id)).mul
        h1).add ?_).add (continuousAt_const.mul h2)
      exact tendsto_finsetSum _ fun j _ =>
        ((continuousAt_id.pow _).mul ((continuousAt_const.mul continuousAt_id).add
          continuousAt_const)).mul (hc j)
    have hlim : Tendsto T (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_cutPlane.mem_nhds zero_mem_cutPlane)] with w hw hwc
      exact ((mul_eq_zero.mp (hzT w hwc)).resolve_left hw).symm
    have h0 := tendsto_nhds_unique (hTc.tendsto.mono_left nhdsWithin_le_nhds) hlim
    rw [hz0]; exact h0
  · exact (mul_eq_zero.mp (hzT z hz)).resolve_left hz0

/-- The full expanded equation for p=q+1. -/
@[dlmf 16.8.E5]
theorem generalizedHypergeometric_expanded_ode_balanced (a b : Multiset ℂ) (h : a.card = b.card + 1)
    (_hb : LowerParametersRegular b)
    {z : ℂ} (hz : z ∈ cutPlane) :
    z ^ b.card * (1 - z) * iteratedDeriv (b.card + 1) (generalizedHypergeometric a b) z +
      (∑ j ∈ Finset.Icc 1 b.card, z ^ (j - 1) *
        (generalizedODEAlpha a j * z + generalizedODEBeta b j) *
            iteratedDeriv j (generalizedHypergeometric a b) z) +
      generalizedODEAlpha a 0 * generalizedHypergeometric a b z = 0 :=
  generalizedHypergeometric_expanded_ode_balanced' a b h hz

end DLMF.Hypergeometric
