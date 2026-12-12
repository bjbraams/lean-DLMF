/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
import DLMF.Heun.Basic.Equation
import DLMFMathlib.Analysis.Complex.CpowLogDeriv
import DLMF.Heun.Fuchsian.Equilibrium
import DLMF.Heun.Fuchsian.Weight
import DLMF.Heun.Fuchsian.GreenIdentity
import DLMF.Heun.Fuchsian.MomentDeterminant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Stieltjes polynomials of the general Fuchsian equation

The equilibrium equations locate the zeros, give a unique polynomial for each
distribution across the gaps, and count the real Stieltjes eigenpolynomials.
-/

public section

open Complex Filter MeasureTheory Set Polynomial
open scoped Topology

noncomputable section

namespace DLMF.Heun

/-! ### Stieltjes polynomials (§31.15) -/

/-- Helper for DLMF 31.15.7: for `S = c ∏_k (X - z_k)` and `S(x) ≠ 0`,
`S'(x) = S(x) ∑_k 1/(x - z_k)`. -/
private lemma eval_derivative_C_mul_prod {n : ℕ} (c : ℂ) (z : Fin n → ℂ) (x : ℂ)
    (hx : (C c * ∏ k, (X - C (z k))).eval x ≠ 0) :
    (derivative (C c * ∏ k, (X - C (z k)))).eval x =
      (C c * ∏ k, (X - C (z k))).eval x * ∑ k, 1 / (x - z k) := by
  classical
  have hne : ∀ k, x - z k ≠ 0 := by
    intro k hk
    apply hx
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, mul_zero]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_prod_finset,
    derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_mul, eval_C,
    eval_finsetSum, eval_prod, eval_sub, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  field_simp [hne k]

/-- A zero of a nonzero polynomial solution of `Π S'' + Γ S' + V S = 0` at which `Π` does not
vanish is simple. -/
private lemma eval_derivative_ne_zero_of_ode {P G V S : ℂ[X]} {x₀ : ℂ}
    (hE : P * derivative (derivative S) + G * derivative S + V * S = 0) (hS : S ≠ 0)
    (hroot : S.IsRoot x₀) (hP : P.eval x₀ ≠ 0) : (derivative S).eval x₀ ≠ 0 := by
  intro h
  have h' : (derivative S).IsRoot x₀ := h
  set m := S.rootMultiplicity x₀ with hm
  have hm1 : 1 < m := (one_lt_rootMultiplicity_iff_isRoot hS).2 ⟨hroot, h'⟩
  have h1 : (derivative S).rootMultiplicity x₀ = m - 1 := derivative_rootMultiplicity_of_root hroot
  have h2 : (derivative (derivative S)).rootMultiplicity x₀ = m - 1 - 1 := by
    rw [derivative_rootMultiplicity_of_root h', h1]
  have hd1 : (X - C x₀) ^ (m - 1) ∣ derivative S := h1 ▸ pow_rootMultiplicity_dvd _ x₀
  have hd0 : (X - C x₀) ^ (m - 1) ∣ S :=
    (pow_dvd_pow _ (Nat.sub_le m 1)).trans (pow_rootMultiplicity_dvd S x₀)
  have hPS : P * derivative (derivative S) = -(G * derivative S + V * S) := by
    linear_combination hE
  have hd : (X - C x₀) ^ (m - 1) ∣ P * derivative (derivative S) := by
    rw [hPS]
    exact (dvd_add (dvd_mul_of_dvd_right hd1 G) (dvd_mul_of_dvd_right hd0 V)).neg_right
  have hP0 : P ≠ 0 := fun h0 => hP (by rw [h0, eval_zero])
  by_cases hz : P * derivative (derivative S) = 0
  · have hS2 : derivative (derivative S) = 0 := (mul_eq_zero.1 hz).resolve_left hP0
    have hdeg := derivative_eq_zero.1 hS2
    rw [natDegree_eq_zero] at hdeg
    obtain ⟨b, hb⟩ := hdeg
    have hb0 : b = 0 := by rw [← hb] at h; simpa using h
    rw [hb0, map_zero] at hb
    have hdeg0 := derivative_eq_zero.1 hb.symm
    rw [natDegree_eq_zero] at hdeg0
    obtain ⟨b', hb'⟩ := hdeg0
    have : b' = 0 := by rw [← hb'] at hroot; simpa using hroot
    exact hS (by rw [← hb', this, map_zero])
  · have := (le_rootMultiplicity_iff hz).2 hd
    rw [rootMultiplicity_mul hz, rootMultiplicity_eq_zero (fun h0 => hP h0), h2] at this
    omega

/-- Logarithmic derivative of `c ∏_{j ∈ s} (X - z_j)`. -/
private lemma eval_derivative_C_mul_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ℂ)
    (z : ι → ℂ) (x : ℂ) (hx : ∀ j ∈ s, x - z j ≠ 0) :
    (derivative (C c * ∏ j ∈ s, (X - C (z j)))).eval x =
      (C c * ∏ j ∈ s, (X - C (z j))).eval x * ∑ j ∈ s, 1 / (x - z j) := by
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_prod_finset,
    derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_mul, eval_C,
    eval_finsetSum, eval_prod, eval_sub, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_prod_erase _ _ hk]
  field_simp [hx k hk]

/-- DLMF 31.15.2: if `S = c ∏_k (X - z_k)` (`c ≠ 0`) is a Stieltjes polynomial and the zero
`z_k` is none of the `a_j`, then `∑_j (γ_j/2)/(z_k - a_j) + ∑_{j ≠ k} 1/(z_k - z_j) = 0`. -/
@[dlmf 31.15.E2]
theorem stieltjes_zeros_equilibrium {N n : ℕ} {a γ : Fin N → ℂ} {V S : ℂ[X]}
    (hS : IsVanVleckStieltjes a γ n V S) {c : ℂ} {z : Fin n → ℂ}
    (hSz : S = C c * ∏ k, (X - C (z k))) (k : Fin n) (hk : ∀ j, z k ≠ a j) :
    ∑ j, (γ j / 2) / (z k - a j) + ∑ j ∈ Finset.univ.erase k, 1 / (z k - z j) = 0 := by
  classical
  set x₀ := z k with hx₀
  have hne : ∀ j, x₀ - a j ≠ 0 := fun j => sub_ne_zero.mpr (hk j)
  have hPi : (fuchsianPi a).eval x₀ ≠ 0 := by
    simp only [fuchsianPi, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hne j
  have hG : (fuchsianGammaPoly a γ).eval x₀ = (fuchsianPi a).eval x₀ * ∑ j, γ j / (x₀ - a j) := by
    simp only [fuchsianGammaPoly, fuchsianPi, eval_finsetSum, eval_mul, eval_C, eval_prod,
      eval_sub, eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    field_simp [hne j]
  set T := C c * ∏ j ∈ Finset.univ.erase k, (X - C (z j)) with hT
  have hST : S = (X - C x₀) * T := by
    rw [hSz, hT, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]; ring
  have hroot : S.IsRoot x₀ := by rw [hST]; simp
  have hD := eval_derivative_ne_zero_of_ode hS.2.2.2 hS.2.2.1 hroot hPi
  have hd1 : derivative S = T + (X - C x₀) * derivative T := by
    rw [hST, derivative_mul]; simp
  have hd2 : derivative (derivative S) = 2 * derivative T +
      (X - C x₀) * derivative (derivative T) := by
    rw [hd1, derivative_add, derivative_mul]; simp; ring
  have hT0 : T.eval x₀ ≠ 0 := by
    rw [hd1] at hD; simpa using hD
  have hzj : ∀ j ∈ Finset.univ.erase k, x₀ - z j ≠ 0 := by
    intro j hj h0
    apply hT0
    simp only [hT, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [Finset.prod_eq_zero hj h0, mul_zero]
  have hTd := eval_derivative_C_mul_prod_finset (Finset.univ.erase k) c z x₀ hzj
  rw [← hT] at hTd
  have hE := congrArg (Polynomial.eval x₀) hS.2.2.2
  rw [hd2, hd1] at hE
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    eval_zero, hG, hTd, hroot.eq_zero, mul_zero, eval_ofNat] at hE
  have hsum : ∑ j, γ j / 2 / (x₀ - a j) = (∑ j, γ j / (x₀ - a j)) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have : (fuchsianPi a).eval x₀ * T.eval x₀ *
      (∑ j, γ j / (x₀ - a j) + 2 * ∑ j ∈ Finset.univ.erase k, 1 / (x₀ - z j)) = 0 := by
    linear_combination hE
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hPi hT0)
  · linear_combination h / 2

/-- DLMF 31.15.3: if `t` is a zero of the Van Vleck polynomial `V` and
`S' = c ∏_j (X - z'_j)` (`c ≠ 0`, `n ≥ 1`), then either `S'(t) = 0` or (for `t` none of the
`a_j`) `∑_j γ_j/(t - a_j) + ∑_j 1/(t - z'_j) = 0`. -/
@[dlmf 31.15.E3]
theorem vanVleck_zeros {N n : ℕ} {a γ : Fin N → ℂ} {V S : ℂ[X]}
    (hS : IsVanVleckStieltjes a γ (n + 1) V S) {c : ℂ} {z' : Fin n → ℂ}
    (hSz : derivative S = C c * ∏ j, (X - C (z' j))) {t : ℂ} (ht : V.eval t = 0)
    (hta : ∀ j, t ≠ a j) :
    (derivative S).eval t = 0 ∨ ∑ j, γ j / (t - a j) + ∑ j, 1 / (t - z' j) = 0 := by
  classical
  by_cases hD : (derivative S).eval t = 0
  · exact Or.inl hD
  right
  have hne : ∀ j, t - a j ≠ 0 := fun j => sub_ne_zero.mpr (hta j)
  have hPi : (fuchsianPi a).eval t ≠ 0 := by
    simp only [fuchsianPi, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hne j
  have hG : (fuchsianGammaPoly a γ).eval t = (fuchsianPi a).eval t * ∑ j, γ j / (t - a j) := by
    simp only [fuchsianGammaPoly, fuchsianPi, eval_finsetSum, eval_mul, eval_C, eval_prod,
      eval_sub, eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    field_simp [hne j]
  have hD2 := eval_derivative_C_mul_prod c z' t (hSz ▸ hD)
  rw [← hSz] at hD2
  have hE := congrArg (Polynomial.eval t) hS.2.2.2
  simp only [eval_add, eval_mul, ht, zero_mul, add_zero, eval_zero,
    hG, hD2] at hE
  have : (fuchsianPi a).eval t * (derivative S).eval t *
      (∑ j, γ j / (t - a j) + ∑ j, 1 / (t - z' j)) = 0 := by
    linear_combination hE
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mul_ne_zero hPi hD)
  · exact h

/-- The zeros of a Stieltjes polynomial that avoid the singular points are distinct. -/
private lemma injective_stieltjes_roots {N n : ℕ} {a γ : Fin N → ℂ} {V S : ℂ[X]}
    (hS : IsVanVleckStieltjes a γ n V S) {c : ℂ} {z : Fin n → ℂ}
    (hSz : S = C c * ∏ k, (X - C (z k))) (hk : ∀ k j, z k ≠ a j) : Function.Injective z := by
  classical
  intro k j hkj
  by_contra hne
  have hne' : j ≠ k := Ne.symm hne
  set x₀ := z k with hx₀
  have hPi : (fuchsianPi a).eval x₀ ≠ 0 := by
    simp only [fuchsianPi, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hk k j)
  set T := C c * ∏ j ∈ Finset.univ.erase k, (X - C (z j)) with hT
  have hST : S = (X - C x₀) * T := by
    rw [hSz, hT, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]; ring
  have hroot : S.IsRoot x₀ := by rw [hST]; simp
  have hD := eval_derivative_ne_zero_of_ode hS.2.2.2 hS.2.2.1 hroot hPi
  have hd1 : derivative S = T + (X - C x₀) * derivative T := by
    rw [hST, derivative_mul]; simp
  have hT0 : T.eval x₀ ≠ 0 := by
    rw [hd1] at hD; simpa using hD
  apply hT0
  simp only [hT, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne', Finset.mem_univ j⟩) (by rw [hkj, sub_self]),
    mul_zero]

/-- Derivative of a coordinate of `Function.update z k x` in `x`. -/
private lemma hasDerivAt_update_apply {n : ℕ} (z : Fin n → ℂ) (k i : Fin n) (t : ℂ) :
    HasDerivAt (fun x => Function.update z k x i) (if i = k then 1 else 0) t := by
  by_cases h : i = k
  · subst h; simpa using hasDerivAt_id' t
  · simp only [Function.update_of_ne h, h, ite_false]; exact hasDerivAt_const t _

/-- `logDeriv g x = g'/g(x)` from `HasDerivAt`. -/
private lemma logDeriv_eq_of_hasDerivAt {g : ℂ → ℂ} {g' x : ℂ} (h : HasDerivAt g g' x) :
    logDeriv g x = g' / g x := by
  rw [logDeriv_apply, h.deriv]

/-- DLMF 31.15.4: the zeros `z_1, …, z_n` of a Stieltjes polynomial
`S = c ∏_k (X - z_k)`, none of them an `a_j`, are critical points of
`G(ζ) = ∏_k ∏_ℓ (ζ_k - a_ℓ)^{γ_ℓ/2} ∏_{j>k} (ζ_k - ζ_j)` (`stieltjesG`, principal powers, for
`z_k - a_ℓ ∈ slitPlane`): every partial derivative `∂G/∂ζ_k` vanishes at `ζ = z`. -/
@[dlmf 31.15.E4, dlmf 31.15.ii]
theorem stieltjes_zeros_critical {N n : ℕ} {a γ : Fin N → ℂ} {V S : ℂ[X]}
    (hS : IsVanVleckStieltjes a γ n V S) {c : ℂ} {z : Fin n → ℂ}
    (hSz : S = C c * ∏ k, (X - C (z k))) (hza : ∀ k ℓ, z k - a ℓ ∈ slitPlane) (k : Fin n) :
    HasDerivAt (fun x => stieltjesG a γ (Function.update z k x)) 0 (z k) := by
  classical
  have hk : ∀ k j, z k ≠ a j := fun k j h => by
    have := hza k j; rw [h, sub_self] at this; exact slitPlane_ne_zero this rfl
  have hinj := injective_stieltjes_roots hS hSz hk
  have heq := stieltjes_zeros_equilibrium hS hSz k (hk k)
  set u : ℂ → Fin n → ℂ := fun x => Function.update z k x with hu
  have hu0 : u (z k) = z := Function.update_eq_self k z
  have hud : ∀ i t, HasDerivAt (fun x => u x i) (if i = k then 1 else 0) t :=
    fun i t => hasDerivAt_update_apply z k i t
  -- factors
  set A : Fin n → Fin N → ℂ → ℂ := fun i ℓ x => (u x i - a ℓ) ^ (γ ℓ / 2) with hA
  set B : Fin n → Fin n → ℂ → ℂ := fun i j x => u x i - u x j with hB
  have hAd : ∀ i ℓ, HasDerivAt (A i ℓ) (γ ℓ / 2 * (if i = k then 1 else 0) / (z i - a ℓ) *
      A i ℓ (z k)) (z k) := by
    intro i ℓ
    have h := HasDerivAt.cpow_const_logDeriv (s := γ ℓ / 2) ((hud i (z k)).sub_const (a ℓ))
      (by simp only [hu0]; exact hza i ℓ)
    convert h using 1
    simp only [hA, hu0]
  have hBd : ∀ i j, HasDerivAt (B i j) ((if i = k then 1 else 0) - (if j = k then 1 else 0))
      (z k) := fun i j => (hud i (z k)).sub (hud j (z k))
  have hA0 : ∀ i ℓ, A i ℓ (z k) ≠ 0 := by
    intro i ℓ
    simp only [hA, hu0]
    exact cpow_ne_zero_iff.2 (Or.inl (sub_ne_zero.2 (hk i ℓ)))
  have hB0 : ∀ i j, i < j → B i j (z k) ≠ 0 := by
    intro i j hij
    simp only [hB, hu0]
    exact sub_ne_zero.2 (hinj.ne hij.ne)
  set F : Fin n → ℂ → ℂ := fun i x =>
    (∏ ℓ, A i ℓ x) * ∏ j ∈ Finset.univ.filter (fun j => i < j), B i j x with hF
  have hf : (fun x => stieltjesG a γ (Function.update z k x)) = fun x => ∏ i, F i x := rfl
  have hFd : ∀ i, DifferentiableAt ℂ (F i) (z k) := fun i =>
    (DifferentiableAt.fun_finsetProd fun ℓ _ => (hAd i ℓ).differentiableAt).mul
      (DifferentiableAt.fun_finsetProd fun j _ => (hBd i j).differentiableAt)
  have hF0 : ∀ i, F i (z k) ≠ 0 := fun i =>
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun ℓ _ => hA0 i ℓ)
      (Finset.prod_ne_zero_iff.2 fun j hj => hB0 i j (Finset.mem_filter.1 hj).2)
  have hlogF : ∀ i, logDeriv (F i) (z k) =
      ∑ ℓ, γ ℓ / 2 * (if i = k then 1 else 0) / (z i - a ℓ) +
        ∑ j ∈ Finset.univ.filter (fun j => i < j),
          ((if i = k then 1 else 0) - (if j = k then 1 else 0)) / (z i - z j) := by
    intro i
    rw [hF, logDeriv_fun_mul (z k) (Finset.prod_ne_zero_iff.2 fun ℓ _ => hA0 i ℓ)
      (Finset.prod_ne_zero_iff.2 fun j hj => hB0 i j (Finset.mem_filter.1 hj).2)
      (DifferentiableAt.fun_finsetProd fun ℓ _ => (hAd i ℓ).differentiableAt)
      (DifferentiableAt.fun_finsetProd fun j _ => (hBd i j).differentiableAt),
      logDeriv_fun_prod (fun ℓ _ => hA0 i ℓ) (fun ℓ _ => (hAd i ℓ).differentiableAt),
      logDeriv_fun_prod (fun j hj => hB0 i j (Finset.mem_filter.1 hj).2)
        (fun j _ => (hBd i j).differentiableAt)]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [logDeriv_eq_of_hasDerivAt (hAd i ℓ), mul_div_cancel_right₀ _ (hA0 i ℓ)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [logDeriv_eq_of_hasDerivAt (hBd i j)]
      simp only [hB, hu0]
  have hlog : logDeriv (fun x => ∏ i, F i x) (z k) = 0 := by
    rw [logDeriv_fun_prod (fun i _ => hF0 i) (fun i _ => hFd i)]
    simp only [hlogF, Finset.sum_add_distrib]
    have e1 : ∀ i, ∑ ℓ, γ ℓ / 2 * (if i = k then 1 else 0) / (z i - a ℓ) =
        if i = k then ∑ ℓ, γ ℓ / 2 / (z k - a ℓ) else 0 := by
      intro i; split_ifs with h
      · subst h; simp
      · simp
    have e2 : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ((if i = k then (1 : ℂ) else 0) - (if j = k then 1 else 0)) / (z i - z j) =
        (if i = k then ∑ j ∈ Finset.univ.filter (fun j => k < j), 1 / (z k - z j) else 0) -
          (if i < k then 1 / (z i - z k) else 0) := by
      intro i
      simp only [sub_div, Finset.sum_sub_distrib]
      congr 1
      · split_ifs with h
        · subst h; rfl
        · simp
      · rw [Finset.sum_filter]
        simp only [ite_div, one_div, zero_div]
        rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
        simp
    simp only [e1, e2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e3 : ∑ j ∈ Finset.univ.erase k, 1 / (z k - z j) =
        ∑ j ∈ Finset.univ.filter (fun j => k < j), 1 / (z k - z j) -
          ∑ i, (if i < k then 1 / (z i - z k) else 0) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), sub_self, div_zero, sub_zero,
        Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy k j with h | h | h
      · have h1 : ¬ j < k := not_lt.2 h.le
        simp [h, h1]
      · subst h; simp
      · have h1 : ¬ k < j := not_lt.2 h.le
        simp only [h1, h, ite_true, ite_false, zero_sub]
        rw [← neg_sub (z j) (z k), div_neg]
    rw [← e3]
    linear_combination heq
  have hfk : (fun x => ∏ i, F i x) (z k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hF0 i
  have hdiff : DifferentiableAt ℂ (fun x => ∏ i, F i x) (z k) :=
    DifferentiableAt.fun_finsetProd fun i _ => hFd i
  have hderiv : deriv (fun x => ∏ i, F i x) (z k) = 0 := by
    have := hlog
    rw [logDeriv_apply, div_eq_zero_iff] at this
    exact this.resolve_right hfk
  rw [hf]
  exact hderiv ▸ hdiff.hasDerivAt

/-- A collision-free equilibrium produces a polynomial solution of the Stieltjes equation. -/
private theorem isVanVleckStieltjes_prod_of_equilibrium {N : ℕ} (hN : 2 ≤ N)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a γ : Fin N → ℂ} {z : ι → ℂ}
    (hzi : Function.Injective z) (hza : ∀ i j, z i ≠ a j)
    (heq : ∀ i, (∑ j, γ j / (z i - a j)) +
      2 * ∑ j ∈ Finset.univ.erase i, 1 / (z i - z j) = 0) :
    ∃ V, IsVanVleckStieltjes a γ (Fintype.card ι) V (∏ i, (X - C (z i))) := by
  let S : ℂ[X] := ∏ i, (X - C (z i))
  let P := fuchsianPi a
  let G := fuchsianGammaPoly a γ
  let T := P * derivative (derivative S) + G * derivative S
  have hm : S.Monic := monic_prod_X_sub_C z Finset.univ
  have hn : S.natDegree = Fintype.card ι := by simp [S]
  have hroot (i : ι) : T.IsRoot (z i) := by
    let U : ℂ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (z j))
    have hSU : S = (X - C (z i)) * U := by
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hd₁ : derivative S = U + (X - C (z i)) * derivative U := by
      rw [hSU, derivative_mul]
      simp
    have hd₂ : derivative (derivative S) =
        2 * derivative U + (X - C (z i)) * derivative (derivative U) := by
      rw [hd₁, derivative_add, derivative_mul]
      simp
      ring
    have hne (j : Fin N) : z i - a j ≠ 0 := sub_ne_zero.mpr (hza i j)
    have hG : G.eval (z i) = P.eval (z i) * ∑ j, γ j / (z i - a j) := by
      simp only [G, P, fuchsianGammaPoly, fuchsianPi, eval_finsetSum, eval_mul, eval_C,
        eval_prod, eval_sub, eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      field_simp [hne j]
    have hD : (derivative U).eval (z i) =
        U.eval (z i) * ∑ j ∈ Finset.univ.erase i, 1 / (z i - z j) := by
      simpa only [U, map_one, one_mul] using
        eval_derivative_C_mul_prod_finset (Finset.univ.erase i) 1 z (z i)
          (fun j hj => sub_ne_zero.mpr (hzi.ne (Finset.ne_of_mem_erase hj).symm))
    change (P * derivative (derivative S) + G * derivative S).eval (z i) = 0
    rw [hd₂, hd₁]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, eval_ofNat, hD, hG]
    linear_combination P.eval (z i) * U.eval (z i) * heq i
  have hdiv : S ∣ T :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hzi.ne hij))))
      (fun i => dvd_iff_isRoot.mpr (hroot i))
  obtain ⟨Q, hQ⟩ := hdiv
  refine ⟨-Q, ?_, hn, hm.ne_zero, ?_⟩
  · rw [natDegree_neg]
    by_cases hQ₀ : Q = 0
    · simp [hQ₀]
    have hP : P.natDegree = N := by simp [P, fuchsianPi]
    have hG : G.natDegree ≤ N - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add, natDegree_finsetProd_X_sub_C_eq_card]
      simp
    have h₁ : (P * derivative (derivative S)).natDegree ≤ S.natDegree + (N - 2) := by
      by_cases hS : 2 ≤ S.natDegree
      · have := natDegree_derivative_le S
        have := natDegree_derivative_le (derivative S)
        have := natDegree_mul_le (p := P) (q := derivative (derivative S))
        omega
      · have hdd : derivative (derivative S) = 0 := by
          apply derivative_eq_zero.mpr
          have := natDegree_derivative_le S
          omega
        simp [hdd]
    have h₂ : (G * derivative S).natDegree ≤ S.natDegree + (N - 2) := by
      by_cases hS : 1 ≤ S.natDegree
      · have := natDegree_derivative_le S
        have := natDegree_mul_le (p := G) (q := derivative S)
        omega
      · have hd : derivative S = 0 := derivative_eq_zero.mpr (by omega)
        simp [hd]
    have hT : T.natDegree ≤ S.natDegree + (N - 2) :=
      (natDegree_add_le _ _).trans (max_le h₁ h₂)
    rw [hQ, natDegree_mul hm.ne_zero hQ₀] at hT
    omega
  · change T + (-Q) * S = 0
    rw [hQ]
    ring

/-- The equilibrium equations for a polynomial product indexed by a finite type. -/
private theorem stieltjes_zeros_equilibrium_fintype {N n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {a γ : Fin N → ℂ} {S V : ℂ[X]} (hS : IsVanVleckStieltjes a γ n V S)
    {z : ι → ℂ} (hSz : S = ∏ i, (X - C (z i))) (hn : Fintype.card ι = n)
    (hza : ∀ i j, z i ≠ a j) (i : ι) :
    (∑ j, γ j / (z i - a j)) +
      2 * ∑ j ∈ Finset.univ.erase i, 1 / (z i - z j) = 0 := by
  classical
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hn
  have hs : S = C 1 * ∏ j : Fin n, (X - C (z (e.symm j))) := by
    rw [hSz, map_one, one_mul]
    exact Fintype.prod_equiv e _ _ (fun j => by simp)
  have he := stieltjes_zeros_equilibrium hS hs (e i) (by simpa using hza i)
  have he' : (∑ j ∈ Finset.univ.erase (e i), 1 / (z i - z (e.symm j))) =
      ∑ j ∈ Finset.univ.erase i, 1 / (z i - z j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    simp only [Equiv.symm_apply_apply, sub_self, div_zero, sub_zero]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  simp only [Equiv.symm_apply_apply] at he
  rw [he'] at he
  have hs₂ : (∑ j, γ j / 2 / (z i - a j)) = (∑ j, γ j / (z i - a j)) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hs₂] at he
  linear_combination 2 * he

/-- Points in distinct gaps are ordered by the gaps. -/
private theorem lt_of_stieltjes_gap_lt {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : StrictMono a)
    {i j : Fin N} (hij : i < j) {s t : ℝ} (hs : s ∈ Ioo (a i.castSucc) (a i.succ))
    (ht : t ∈ Ioo (a j.castSucc) (a j.succ)) : s < t := by
  have h : i.succ ≤ j.castSucc := Fin.le_def.mpr (Fin.lt_def.mp hij)
  exact hs.2.trans ((ha.monotone h).trans_lt ht.1)

/-- The ordered real roots of a Stieltjes polynomial with prescribed counts exhaust its degree. -/
private theorem exists_ordered_roots_stieltjes {N : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) {m : Fin N → ℕ} {S : ℂ[X]} (hS : IsStieltjesOfIndex a γ m S) :
    ∃ x : (Σ j : Fin N, Fin (m j)) → ℝ, Function.Injective x ∧
      (∀ j, StrictMono fun k => x ⟨j, k⟩) ∧ (∀ i, x i ∈ Ioo (a i.1.castSucc) (a i.1.succ)) ∧
      S = ∏ i, (X - C ((x i : ℝ) : ℂ)) := by
  classical
  let ι := Σ j : Fin N, Fin (m j)
  obtain ⟨hm, ⟨V, hV⟩, hcard⟩ := hS
  let p (j : Fin N) (z : ℂ) := z.im = 0 ∧ z.re ∈ Ioo (a j.castSucc) (a j.succ)
  let t (j : Fin N) := (S.roots.filter (p j)).toFinset
  have ht (j : Fin N) (z : ℂ) : z ∈ t j ↔ z ∈ S.roots ∧ p j z := by simp [t]
  have hz (j : Fin N) {z : ℂ} (hz : z ∈ t j) : (z.re : ℂ) = z :=
    Complex.ext rfl (by simpa using ((ht j z).mp hz).2.1.symm)
  have hc (j : Fin N) : (t j).card = m j := by
    have hnd : (S.roots.filter (p j)).Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro z
      by_cases hp : p j z
      · rw [Multiset.count_filter_of_pos hp, count_roots]
        by_contra hmul
        have hmul' : 1 < S.rootMultiplicity z := lt_of_not_ge hmul
        obtain ⟨hroot, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hm.ne_zero).mp hmul'
        have hh : (fuchsianPi (fun k => (a k : ℂ))).eval z ≠ 0 := by
          simp only [fuchsianPi, eval_prod, eval_sub, eval_X, eval_C]
          refine Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr ?_
          intro h
          exact stieltjes_mem_Ioo_ne ha hp.2 k (by simpa using congrArg Complex.re h)
        exact eval_derivative_ne_zero_of_ode hV.2.2.2 hm.ne_zero hroot hh hd
      · rw [Multiset.count_filter_of_neg hp]
        exact Nat.zero_le _
    exact (Multiset.toFinset_card_of_nodup hnd).trans (hcard j)
  let r (j : Fin N) := (t j).image Complex.re
  have hr (j : Fin N) : (r j).card = m j := by
    rw [Finset.card_image_of_injOn]
    · exact hc j
    · intro z hz' w hw' h
      rw [← hz j hz', ← hz j hw', h]
  let x (i : ι) := (r i.1).orderEmbOfFin (hr i.1) i.2
  have hxr (i : ι) : x i ∈ r i.1 := Finset.orderEmbOfFin_mem _ _ _
  have hxz (i : ι) : (x i : ℂ) ∈ t i.1 := by
    obtain ⟨z, hzt, hz'⟩ := Finset.mem_image.mp (hxr i)
    rw [← hz', hz i.1 hzt]
    exact hzt
  have hx (i : ι) : x i ∈ Ioo (a i.1.castSucc) (a i.1.succ) := by
    simpa using ((ht i.1 (x i)).mp (hxz i)).2.2
  have hmono (j : Fin N) : StrictMono (fun k => x ⟨j, k⟩) :=
    ((r j).orderEmbOfFin (hr j)).strictMono
  have hxi : Function.Injective x := by
    intro i j h
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim ((lt_of_stieltjes_gap_lt ha hlt (hx i) (hx j)).ne h)
    · rcases i with ⟨i, k⟩
      rcases j with ⟨j, l⟩
      change i = j at heq
      subst j
      exact congrArg (Sigma.mk i) ((hmono i).injective h)
    · exact False.elim ((lt_of_stieltjes_gap_lt ha hgt (hx j) (hx i)).ne h.symm)
  refine ⟨x, hxi, hmono, hx, ?_⟩
  let T : ℂ[X] := ∏ i, (X - C ((x i : ℝ) : ℂ))
  have hTm : T.Monic := monic_prod_X_sub_C (fun i => (x i : ℂ)) Finset.univ
  have hT : T.natDegree = S.natDegree := by rw [hV.2.1]; simp [T, ι, Fintype.card_sigma]
  have hdvd : T ∣ S :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
        (fun h => hxi.ne hij (Complex.ofReal_injective h)))))
      (fun i => dvd_iff_isRoot.mpr (isRoot_of_mem_roots ((ht i.1 _).mp (hxz i)).1))
  obtain ⟨Q, hQ⟩ := hdvd
  have hQm : Q.Monic := hTm.of_mul_monic_left (hQ ▸ hm)
  have hd : Q.natDegree = 0 := by
    rw [hQ, natDegree_mul hTm.ne_zero hQm.ne_zero] at hT
    omega
  change S = T
  rw [hQ, hQm.natDegree_eq_zero.mp hd, mul_one]

/-- The equilibrium equations for ordered roots in the separate gaps, with real coefficients. -/
private theorem stieltjes_equilibrium_of_ordered_roots {N : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) {m : Fin N → ℕ} {S : ℂ[X]} (hS : IsStieltjesOfIndex a γ m S)
    {x : (Σ j : Fin N, Fin (m j)) → ℝ}
    (hx : ∀ i, x i ∈ Ioo (a i.1.castSucc) (a i.1.succ))
    (hprod : S = ∏ i, (X - C ((x i : ℝ) : ℂ))) (i : Σ j : Fin N, Fin (m j)) :
    (∑ k, γ k / (x i - a k)) + 2 * ∑ l ∈ Finset.univ.erase i, 1 / (x i - x l) = 0 := by
  classical
  obtain ⟨V, hV⟩ := hS.2.1
  apply Complex.ofReal_injective
  push_cast
  exact stieltjes_zeros_equilibrium_fintype hV hprod (by simp [Fintype.card_sigma])
    (fun j k h => stieltjes_mem_Ioo_ne ha (hx j) k (Complex.ofReal_injective h)) i

/-- The number of roots of the monic product in each gap is the size of its index block. -/
private theorem rootCountIoo_prod_stieltjes {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (m : Fin N → ℕ) {x : (Σ j : Fin N, Fin (m j)) → ℝ}
    (hx : ∀ i, x i ∈ Ioo (a i.1.castSucc) (a i.1.succ)) (j : Fin N) :
    rootCountIoo (∏ i, (X - C ((x i : ℝ) : ℂ))) (a j.castSucc) (a j.succ) = m j := by
  classical
  let ι := Σ j : Fin N, Fin (m j)
  have hr : (∏ i, (X - C ((x i : ℝ) : ℂ))).roots =
      (Finset.univ : Finset ι).val.map (fun i => (x i : ℂ)) := by
    rw [← roots_multiset_prod_X_sub_C ((Finset.univ : Finset ι).val.map
      (fun i => (x i : ℂ))), Multiset.map_map, Finset.prod_map_val]
    rfl
  have hblock (i : ι) : (x i ∈ Ioo (a j.castSucc) (a j.succ)) ↔ i.1 = j := by
    constructor
    · intro hi
      rcases lt_trichotomy i.1 j with h | h | h
      · exact False.elim ((lt_of_stieltjes_gap_lt ha h (hx i) hi).false)
      · exact h
      · exact False.elim ((lt_of_stieltjes_gap_lt ha h hi (hx i)).false)
    · intro hi
      rw [← hi]
      exact hx i
  rw [rootCountIoo, hr, Multiset.filter_map, Multiset.card_map]
  change ((Finset.univ : Finset ι).filter (fun i => (x i : ℂ).im = 0 ∧
    a j.castSucc < (x i : ℂ).re ∧ (x i : ℂ).re < a j.succ)).card = _
  have hf : (Finset.univ : Finset ι).filter
      (fun i => (x i : ℂ).im = 0 ∧ a j.castSucc < (x i : ℂ).re ∧
        (x i : ℂ).re < a j.succ) = ({j} : Finset (Fin N)).sigma (fun _ => Finset.univ) := by
    ext i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ofReal_im, ofReal_re,
      Finset.mem_sigma, Finset.mem_singleton, and_true, mem_Ioo] using hblock i
  rw [hf, Finset.card_sigma, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]

/-- DLMF 31.15.5–31.15.6 and §31.15(iii): for real `a_0 < a_1 < ⋯ < a_N` and `γ_j > 0`, for
every multi-index `𝐦 = (m_0, …, m_{N-1})` there is a unique monic Stieltjes polynomial with
exactly `m_j` zeros in `(a_j, a_{j+1})` (so the `(n+N-1 choose N-1)` distributions of
`n = ∑ m_j` zeros give exactly that many Stieltjes polynomials of degree `n`). -/
@[dlmf 31.15.E5, dlmf 31.15.E6, dlmf 31.15.iii]
theorem existsUnique_stieltjesOfIndex {N : ℕ} {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (hγ : ∀ j, 0 < γ j) (m : Fin N → ℕ) : ∃! S, IsStieltjesOfIndex a γ m S := by
  classical
  obtain ⟨x, hxi, hx, heq⟩ := exists_stieltjes_equilibrium ha hγ m
  let S : ℂ[X] := ∏ i, (X - C ((x i : ℝ) : ℂ))
  have hS : IsStieltjesOfIndex a γ m S := by
    refine ⟨monic_prod_X_sub_C (fun i => (x i : ℂ)) Finset.univ, ?_,
      rootCountIoo_prod_stieltjes ha m hx⟩
    by_cases hN : 1 ≤ N
    · have hcomplex (i : Σ j : Fin N, Fin (m j)) :
          (∑ k, (γ k : ℂ) / ((x i : ℂ) - (a k : ℂ))) +
            2 * ∑ l ∈ Finset.univ.erase i, 1 / ((x i : ℂ) - (x l : ℂ)) = 0 := by
        exact_mod_cast heq i
      simpa only [S, Fintype.card_sigma, Fintype.card_fin, Function.comp_apply] using
        isVanVleckStieltjes_prod_of_equilibrium (by omega : 2 ≤ N + 1)
          (Complex.ofReal_injective.comp hxi)
          (fun i k h => stieltjes_mem_Ioo_ne ha (hx i) k (Complex.ofReal_injective h)) hcomplex
    · have hN₀ : N = 0 := by omega
      subst N
      have hS₁ : S = 1 := Finset.prod_of_isEmpty _
      refine ⟨0, ?_⟩
      rw [hS₁]
      simp [IsVanVleckStieltjes, IsStieltjesEquation]
  refine ⟨S, hS, fun T hT => ?_⟩
  obtain ⟨u, hui, humo, hu, hSu⟩ := exists_ordered_roots_stieltjes ha hS
  obtain ⟨v, hvi, hvmo, hv, hTv⟩ := exists_ordered_roots_stieltjes ha hT
  have hord (i j : Σ j : Fin N, Fin (m j)) : u i < u j ↔ v i < v j := by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact iff_of_true (lt_of_stieltjes_gap_lt ha hlt (hu i) (hu j))
        (lt_of_stieltjes_gap_lt ha hlt (hv i) (hv j))
    · rcases i with ⟨i, k⟩
      rcases j with ⟨j, l⟩
      change i = j at heq
      subst j
      exact ((humo i).lt_iff_lt).trans ((hvmo i).lt_iff_lt).symm
    · exact iff_of_false (lt_of_stieltjes_gap_lt ha hgt (hu j) (hu i)).not_gt
        (lt_of_stieltjes_gap_lt ha hgt (hv j) (hv i)).not_gt
  have he := eq_of_stieltjes_equilibrium ha hγ Sigma.fst hui hvi hu hv hord
    (stieltjes_equilibrium_of_ordered_roots ha hS hu hSu)
    (stieltjes_equilibrium_of_ordered_roots ha hT hv hTv)
  rw [hSu, hTv, he]

/-- The selected Stieltjes polynomial has its prescribed root distribution. -/
theorem isStieltjesOfIndex_stieltjesPoly {N : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) (hγ : ∀ k, 0 < γ k) (m : Fin N → ℕ) :
    IsStieltjesOfIndex a γ m (stieltjesPoly a γ m) := by
  have hu := existsUnique_stieltjesOfIndex ha hγ m
  rw [stieltjesPoly_def, dite_eq_left hu]
  exact hu.exists.choose_spec

/-- The selected polynomial is real on the real axis. -/
theorem stieltjesPoly_eval_conj_eq {N : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) (hγ : ∀ k, 0 < γ k) (m : Fin N → ℕ) (x : ℝ) :
    (starRingEnd ℂ) ((stieltjesPoly a γ m).eval (x : ℂ)) =
      (stieltjesPoly a γ m).eval (x : ℂ) := by
  obtain ⟨t, -, -, -, hT⟩ :=
    exists_ordered_roots_stieltjes ha (isStieltjesOfIndex_stieltjesPoly ha hγ m)
  rw [hT, eval_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- Positive exponents exclude every singular point from the zero set. -/
private theorem not_isRoot_stieltjes_singularity {M n : ℕ} {a γ : Fin M → ℝ}
    (ha : StrictMono a) (hγ : ∀ j, 0 < γ j) {V S : ℂ[X]}
    (hS : IsVanVleckStieltjes (fun j => (a j : ℂ)) (fun j => (γ j : ℂ)) n V S)
    (i : Fin M) : ¬ S.IsRoot (a i : ℂ) := by
  classical
  intro hi
  let c : ℂ := a i
  let L : ℂ[X] := X - C c
  have hc : 0 < S.rootMultiplicity c := (rootMultiplicity_pos hS.2.2.1).mpr hi
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨Q, hQ, hQd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd S hS.2.2.1 c
  have hQe : Q.eval c ≠ 0 := fun h => hQd (dvd_iff_isRoot.mpr h)
  have hSf : S = L ^ (k + 1) * Q := by simpa only [hk, L, Nat.succ_eq_add_one] using hQ
  let R : ℂ[X] := C ((k : ℂ) + 1) * Q + L * derivative Q
  have hdS : derivative S = L ^ k * R := by
    rw [hSf, derivative_mul, derivative_pow_succ, pow_succ]
    have hL : derivative L = 1 := by simp [L]
    rw [hL, mul_one]
    dsimp only [R]
    ring
  have hLd : L * derivative (derivative S) =
      L ^ k * (C (k : ℂ) * R + L * derivative R) := by
    rw [hdS, derivative_mul, derivative_pow]
    have hL : derivative L = 1 := by simp [L]
    rw [hL, mul_one]
    by_cases h : k = 0
    · simp [h]
    · have hpow : L * L ^ (k - 1) = L ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [mul_add, ← mul_assoc L, mul_left_comm L (C (k : ℂ)), hpow]
      ring
  let P : ℂ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (a j : ℂ))
  let G := fuchsianGammaPoly (fun j => (a j : ℂ)) (fun j => (γ j : ℂ))
  have hP : fuchsianPi (fun j => (a j : ℂ)) = L * P :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hP₀ : P.eval c ≠ 0 := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
      ha.injective.ne (Finset.ne_of_mem_erase hj).symm (Complex.ofReal_injective h)
  have hG : G.eval c = (γ i : ℂ) * P.eval c := by
    simp only [G, P, fuchsianGammaPoly, eval_finsetSum, eval_mul, eval_C, eval_prod,
      eval_sub, eval_X]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_eq_left.mpr]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hi' : i ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ _⟩
    rw [Finset.prod_eq_zero hi' (sub_self c), mul_zero]
  have hL₀ : L.eval c = 0 := by simp [L]
  have hR₀ : R.eval c ≠ 0 := by
    simp only [R, eval_add, eval_mul, eval_C, hL₀, zero_mul, add_zero]
    exact mul_ne_zero (by exact_mod_cast (show (k : ℝ) + 1 ≠ 0 by positivity)) hQe
  have hEq := hS.2.2.2
  change fuchsianPi (fun j => (a j : ℂ)) * derivative (derivative S) +
    G * derivative S + V * S = 0 at hEq
  rw [hP, mul_comm L P, mul_assoc P L, hLd, hdS, hSf] at hEq
  have he : L ^ k * (P * (C (k : ℂ) * R + L * derivative R) + G * R + V * L * Q) = 0 := by
    linear_combination hEq
  have hLₙ : L ≠ 0 := X_sub_C_ne_zero c
  have he' := congrArg (Polynomial.eval c) ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hLₙ))
  simp only [eval_add, eval_mul, eval_C, hL₀, zero_mul, mul_zero, add_zero, hG, eval_zero] at he'
  have he'' : ((k : ℂ) + γ i) * P.eval c * R.eval c = 0 := by linear_combination he'
  have hh : ((k : ℂ) + γ i) ≠ 0 := by
    exact_mod_cast (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (hγ i)).ne'
  exact (mul_ne_zero (mul_ne_zero hh hP₀) hR₀) he''

/-- For positive exponents, the roots are real and lie strictly between the extreme
singularities. -/
private theorem stieltjes_root_location {N n : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) (hγ : ∀ j, 0 < γ j) {V S : ℂ[X]} (hm : S.Monic)
    (hS : IsVanVleckStieltjes (fun j => (a j : ℂ)) (fun j => (γ j : ℂ)) n V S) :
    ∃ z : Fin n → ℂ, S.roots = Finset.univ.val.map z ∧
      ∀ i, (z i).im = 0 ∧ (z i).re ∈ Ioo (a 0) (a (Fin.last N)) ∧ ∀ j, (z i).re ≠ a j := by
  classical
  let L := S.roots.toList
  have hL : L.length = n := by
    simpa only [L, Multiset.length_toList, ← (IsAlgClosed.splits S).natDegree_eq_card_roots]
      using hS.2.1
  let z : Fin n → ℂ := fun i => L[i.val]'(hL.symm ▸ i.isLt)
  have hz : Finset.univ.val.map z = S.roots := by
    rw [Fin.univ_val_map]
    have he : List.ofFn z = L := List.ext_getElem (by simp [hL]) fun i _ _ => by simp [z]
    rw [he]
    exact Multiset.coe_toList _
  have hp : S = ∏ i, (X - C (z i)) := by
    rw [(IsAlgClosed.splits S).eq_prod_roots_of_monic hm, ← hz, Multiset.map_map,
      Finset.prod_map_val]
    rfl
  have hza (i : Fin n) (j : Fin (N + 1)) : z i ≠ (a j : ℂ) := by
    have hr : z i ∈ S.roots := hz ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    exact fun h => not_isRoot_stieltjes_singularity ha hγ hS j (h ▸ isRoot_of_mem_roots hr)
  have he := stieltjes_zeros_equilibrium_fintype hS hp (Fintype.card_fin n) hza
  have noImaginaryExtremum (s : ℝ) (i : Fin n) : s * (z i).im ≤ 0 := by
    by_contra hi
    have hi' : 0 < s * (z i).im := lt_of_not_ge hi
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => s * (z j).im)
      ⟨i, Finset.mem_univ _⟩
    have hj₀ := hi'.trans_le (hj i (Finset.mem_univ i))
    have hExt (k : Fin (N + 1)) : s * ((γ k : ℂ) / (z j - (a k : ℂ))).im < 0 := by
      simp only [div_im, ofReal_im, zero_mul, zero_div, ofReal_re, zero_sub, sub_im, sub_zero]
      have hden := normSq_pos.mpr (sub_ne_zero.mpr (hza j k))
      rw [show s * -(γ k * (z j).im / normSq (z j - (a k : ℂ))) =
          -(γ k * (s * (z j).im)) / normSq (z j - (a k : ℂ)) by ring]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (hγ k) hj₀)) hden
    have hInt (l : Fin n) :
        s * ((1 : ℂ) / (z j - z l)).im ≤ 0 := by
      rw [one_div, inv_im, sub_im, ← mul_div_assoc, mul_neg]
      apply div_nonpos_of_nonpos_of_nonneg _ (normSq_nonneg _)
      rw [neg_nonpos, mul_sub]
      exact sub_nonneg.mpr (hj l (Finset.mem_univ l))
    have hE := Finset.sum_lt_sum (s := Finset.univ) (fun k _ => (hExt k).le)
      ⟨0, Finset.mem_univ _, hExt 0⟩
    have hI := Finset.sum_nonpos (s := Finset.univ.erase j) (fun l _ => hInt l)
    have h := congrArg Complex.im (he j)
    simp only [add_im, im_sum, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at h
    simp only [Finset.sum_const_zero, ← Finset.mul_sum] at hE hI
    linarith [congrArg (s * ·) h]
  have him (i : Fin n) : (z i).im = 0 := by
    have hle := noImaginaryExtremum 1 i
    have hge := noImaginaryExtremum (-1) i
    linarith
  let x (i : Fin n) := (z i).re
  have hzreal (i : Fin n) : (x i : ℂ) = z i := Complex.ext rfl (by simp [him])
  have hxa (i : Fin n) (k : Fin (N + 1)) : x i ≠ a k := by
    intro hs
    exact hza i k (by rw [← hzreal, hs])
  have hEq (i : Fin n) : (∑ k, γ k / (x i - a k)) +
      2 * ∑ l ∈ Finset.univ.erase i, 1 / (x i - x l) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simp only [hzreal]
    exact he i
  have hlo (i : Fin n) : a 0 < x i := by
    by_contra! hi
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ x ⟨i, Finset.mem_univ _⟩
    have hk (k : Fin (N + 1)) : x j < a k :=
      lt_of_le_of_ne (((hj i (Finset.mem_univ i)).trans hi).trans (ha.monotone (Fin.zero_le k)))
        (hxa j k)
    have hext := Finset.sum_lt_sum (s := Finset.univ)
      (fun k _ => (div_neg_of_pos_of_neg (hγ k) (sub_neg.mpr (hk k))).le)
      ⟨0, Finset.mem_univ _, div_neg_of_pos_of_neg (hγ 0) (sub_neg.mpr (hk 0))⟩
    have hint := Finset.sum_nonpos (s := Finset.univ.erase j) (fun l _ =>
      div_nonpos_of_nonneg_of_nonpos zero_le_one (sub_nonpos.mpr (hj l (Finset.mem_univ l))))
    simp only [Finset.sum_const_zero] at hext
    linarith [hEq j]
  have hhi (i : Fin n) : x i < a (Fin.last N) := by
    by_contra! hi
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ x ⟨i, Finset.mem_univ _⟩
    have hk (k : Fin (N + 1)) : a k < x j :=
      lt_of_le_of_ne (((ha.monotone (Fin.le_last k)).trans hi).trans (hj i (Finset.mem_univ i)))
        (hxa j k).symm
    have hext := Finset.sum_lt_sum (s := Finset.univ)
      (fun k _ => (div_pos (hγ k) (sub_pos.mpr (hk k))).le)
      ⟨0, Finset.mem_univ _, div_pos (hγ 0) (sub_pos.mpr (hk 0))⟩
    have hint := Finset.sum_nonneg (s := Finset.univ.erase j) (fun l _ =>
      div_nonneg zero_le_one (sub_nonneg.mpr (hj l (Finset.mem_univ l))))
    simp only [Finset.sum_const_zero] at hext
    linarith [hEq j]
  exact ⟨z, hz.symm, fun i => ⟨him i, ⟨hlo i, hhi i⟩, hxa i⟩⟩

/-- A real point between the extreme singularities and avoiding them belongs to a gap. -/
private theorem exists_stieltjes_gap {N : ℕ} {a : Fin (N + 1) → ℝ}
    {x : ℝ} (hx : x ∈ Ioo (a 0) (a (Fin.last N))) (hne : ∀ j, x ≠ a j) :
    ∃ j : Fin N, x ∈ Ioo (a j.castSucc) (a j.succ) := by
  classical
  let T := Finset.univ.filter (fun j => a j < x)
  have ht : T.Nonempty := ⟨0, by simp [T, hx.1]⟩
  let k := T.max' ht
  have hk : a k < x := (Finset.mem_filter.mp (Finset.max'_mem T ht)).2
  have hklt : k < Fin.last N :=
    lt_of_le_of_ne (Fin.le_last k) (fun h => hk.not_ge (h ▸ hx.2.le))
  let j : Fin N := ⟨k.val, Fin.lt_def.mp hklt⟩
  have hcast : j.castSucc = k := Fin.ext rfl
  have hsucc : k < j.succ := by
    change k.val < k.val + 1
    omega
  have hj : ¬ a j.succ < x := fun h =>
    (Finset.le_max' T _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).not_gt hsucc
  exact ⟨j, hcast.symm ▸ hk, lt_of_le_of_ne (le_of_not_gt hj) (hne j.succ)⟩

/-- DLMF 31.15.5–31.15.6, the count: with at least two singular points, the monic
Stieltjes polynomials of degree `n` are exactly the `(n+N-1 choose N-1)` polynomials
`S_𝐦`, `∑ m_j = n` (here with `N + 1` singular points). -/
@[dlmf 31.15.E5, dlmf 31.15.E6]
theorem stieltjes_card {N : ℕ} {a γ : Fin (N + 1) → ℝ} (hN : 1 ≤ N) (ha : StrictMono a)
    (hγ : ∀ j, 0 < γ j) (n : ℕ) :
    {S : ℂ[X] | S.Monic ∧ ∃ V, IsVanVleckStieltjes (fun j => (a j : ℂ)) (fun j => (γ j : ℂ)) n
      V S}.encard = ((n + N - 1).choose (N - 1) : ℕ) := by
  classical
  let L : Set ℂ[X] := {S | S.Monic ∧ ∃ V, IsVanVleckStieltjes (fun j => (a j : ℂ))
    (fun j => (γ j : ℂ)) n V S}
  let M := Finset.piAntidiag (Finset.univ : Finset (Fin N)) n
  have hM (m : Fin N → ℕ) : m ∈ M ↔ ∑ j, m j = n := by simp [M]
  have hpoly (m : M) : IsStieltjesOfIndex a γ m.1 (stieltjesPoly a γ m.1) :=
    isStieltjesOfIndex_stieltjesPoly ha hγ m.1
  let f (m : M) : L := ⟨stieltjesPoly a γ m.1, (hpoly m).1, by
    have h := (hpoly m).2.1
    rwa [(hM m.1).mp m.2] at h⟩
  have hfi : Function.Injective f := by
    intro m l he
    apply Subtype.ext
    funext j
    have hp := congrArg Subtype.val he
    exact ((hpoly m).2.2 j).symm.trans
      ((congrArg (fun S => rootCountIoo S (a j.castSucc) (a j.succ)) hp).trans ((hpoly l).2.2 j))
  have hfs : Function.Surjective f := by
    intro S
    obtain ⟨hm, V, hV⟩ := S.2
    obtain ⟨z, hz, hzI⟩ := stieltjes_root_location ha hγ hm hV
    let j (i : Fin n) : Fin N := (exists_stieltjes_gap (hzI i).2.1 (hzI i).2.2).choose
    have hj (i : Fin n) : (z i).re ∈ Ioo (a (j i).castSucc) (a (j i).succ) :=
      (exists_stieltjes_gap (hzI i).2.1 (hzI i).2.2).choose_spec
    let m (k : Fin N) := rootCountIoo S.1 (a k.castSucc) (a k.succ)
    have hmcard (k : Fin N) : m k = (Finset.univ.filter (fun i => j i = k)).card := by
      simp only [m, rootCountIoo, hz, Multiset.filter_map, Multiset.card_map]
      change (Finset.univ.filter (fun i => (z i).im = 0 ∧
        a k.castSucc < (z i).re ∧ (z i).re < a k.succ)).card = _
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hzI i).1]
      change (z i).re ∈ Ioo (a k.castSucc) (a k.succ) ↔ j i = k
      constructor
      · intro hi
        rcases lt_trichotomy (j i) k with h | h | h
        · exact False.elim ((lt_of_stieltjes_gap_lt ha h (hj i) hi).false)
        · exact h
        · exact False.elim ((lt_of_stieltjes_gap_lt ha h hi (hj i)).false)
      · intro hi
        rw [← hi]
        exact hj i
    have hsum : ∑ k, m k = n := by
      simp_rw [hmcard]
      rw [← Finset.card_eq_sum_card_fiberwise
        (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => Finset.mem_univ (j i)),
        Finset.card_univ, Fintype.card_fin]
    let m' : M := ⟨m, (hM m).mpr hsum⟩
    have hS : IsStieltjesOfIndex a γ m S.1 := by
      refine ⟨hm, ⟨V, ?_⟩, fun _ => rfl⟩
      rwa [hsum]
    refine ⟨m', Subtype.ext ?_⟩
    exact (existsUnique_stieltjesOfIndex ha hγ m).unique (hpoly m') hS
  change L.encard = _
  rw [Set.encard_congr (Equiv.ofBijective f ⟨hfi, hfs⟩).symm, Set.encard_coe_eq_coe_finsetCard]
  have hcardM : M.card = (n + N - 1).choose (N - 1) := by
    dsimp only [M]
    rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ,
      Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin, add_comm N n]
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [hcardM]

/-- DLMF 31.15.7: if `S = c ∏_k (X - z_k)` is a Stieltjes polynomial with Van Vleck polynomial
`V`, the `a_j` are distinct and `S(a_j) ≠ 0`, then the accessory parameter of 31.14.1
(`V/∏(X - a_k) = ∑_j q_j/(X - a_j)`), `q_j = V(a_j)/∏_{k≠j}(a_j - a_k)`, equals
`γ_j ∑_k 1/(z_k - a_j)`. DLMF states this under the hypotheses 31.15.5–31.15.6 (real
`a_0 < ⋯ < a_N`, `γ_j > 0`), which imply `S(a_j) ≠ 0`; here `S(a_j) ≠ 0` is assumed directly and
the `a_j`, `γ_j` are arbitrary complex numbers. -/
@[dlmf 31.15.E7]
theorem stieltjes_accessory {N n : ℕ} {a γ : Fin N → ℂ} (ha : Function.Injective a)
    {V S : ℂ[X]} (hS : IsVanVleckStieltjes a γ n V S) {c : ℂ} {z : Fin n → ℂ}
    (hSz : S = C c * ∏ k, (X - C (z k))) (j : Fin N) (hSa : S.eval (a j) ≠ 0) :
    V.eval (a j) / ∏ k ∈ Finset.univ.erase j, (a j - a k) = γ j * ∑ k, 1 / (z k - a j) := by
  classical
  have hE := congrArg (Polynomial.eval (a j)) hS.2.2.2
  have hPi : (fuchsianPi a).eval (a j) = 0 := by
    simp only [fuchsianPi, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  have hP0 : ∏ k ∈ Finset.univ.erase j, (a j - a k) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr ?_
    exact ha.ne (Finset.ne_of_mem_erase hk).symm
  have hG : (fuchsianGammaPoly a γ).eval (a j) = γ j * ∏ k ∈ Finset.univ.erase j, (a j - a k) := by
    simp only [fuchsianGammaPoly, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_left.mpr]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm,
      Finset.mem_univ j⟩) (sub_self _), mul_zero]
  have hD := eval_derivative_C_mul_prod c z (a j) (hSz ▸ hSa)
  rw [← hSz] at hD
  simp only [eval_add, eval_mul, hPi, hG, zero_mul, zero_add,
    eval_zero] at hE
  rw [hD] at hE
  field_simp
  have hneg : ∑ k, 1 / (z k - a j) = -∑ k, 1 / (a j - z k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← neg_sub, div_neg]
  rw [hneg]
  apply mul_right_cancel₀ hSa
  linear_combination hE

/-- A fixed Van Vleck term has at most one monic solution for positive exponents. -/
private theorem eq_of_isVanVleckStieltjes_same {N n₁ n₂ : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) (hγ : ∀ i, 0 < γ i) {V S T : ℂ[X]} (hm : S.Monic) (ht : T.Monic)
    (hS : IsVanVleckStieltjes (fun j => (a j : ℂ)) (fun j => (γ j : ℂ)) n₁ V S)
    (hT : IsVanVleckStieltjes (fun j => (a j : ℂ)) (fun j => (γ j : ℂ)) n₂ V T) : S = T := by
  let c : ℂ := a 0
  let U := C (T.eval c) * S - C (S.eval c) * T
  have hU₀ : U.IsRoot c := by
    change U.eval c = 0
    simp only [U, eval_sub, eval_mul, eval_C]
    ring
  have hU : U = 0 := by
    by_contra hn
    have heq : IsStieltjesEquation (fun j => (a j : ℂ)) (fun j => (γ j : ℂ)) V U := by
      let p := fuchsianPi (fun j => (a j : ℂ))
      let g := fuchsianGammaPoly (fun j => (a j : ℂ)) (fun j => (γ j : ℂ))
      have hs : p * S.derivative.derivative + g * S.derivative + V * S = 0 := hS.2.2.2
      have ht' : p * T.derivative.derivative + g * T.derivative + V * T = 0 := hT.2.2.2
      change p * U.derivative.derivative + g * U.derivative + V * U = 0
      simp only [U, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
      linear_combination C (T.eval c) * hs - C (S.eval c) * ht'
    exact not_isRoot_stieltjes_singularity ha hγ
      (show IsVanVleckStieltjes _ _ U.natDegree V U from ⟨hS.1, rfl, hn, heq⟩) 0 hU₀
  have h := sub_eq_zero.mp hU
  have hl := congrArg leadingCoeff h
  simp only [leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, ht.leadingCoeff, mul_one] at hl
  rw [hl] at h
  refine mul_left_cancel₀ (C_ne_zero.mpr ?_) h
  exact not_isRoot_stieltjes_singularity ha hγ hS 0

/-- DLMF 31.15.8–31.15.12: for distinct multi-indices `𝐦 ≠ 𝐥` the products
`S_𝐦(z_0) ⋯ S_𝐦(z_{N-1})` and `S_𝐥(z_0) ⋯ S_𝐥(z_{N-1})` are orthogonal in `L²_ρ(Q)`. -/
@[dlmf 31.15.E8, dlmf 31.15.E9, dlmf 31.15.E10, dlmf 31.15.E11, dlmf 31.15.E12]
theorem stieltjesProduct_orthogonal {N : ℕ} {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (hγ : ∀ j, 0 < γ j) {m l : Fin N → ℕ} (hml : m ≠ l) :
    stieltjesInner a γ (stieltjesProduct a γ m) (stieltjesProduct a γ l) = 0 := by
  classical
  have hN : 0 < N := by
    by_contra! h
    have : N = 0 := by omega
    subst N
    exact hml (Subsingleton.elim m l)
  let S := stieltjesPoly a γ m
  let T := stieltjesPoly a γ l
  have hs : IsStieltjesOfIndex a γ m S := isStieltjesOfIndex_stieltjesPoly ha hγ m
  have ht : IsStieltjesOfIndex a γ l T := isStieltjesOfIndex_stieltjesPoly ha hγ l
  obtain ⟨V₁, hV₁⟩ := hs.2.1
  obtain ⟨V₂, hV₂⟩ := ht.2.1
  let V := V₁ - V₂
  have hV : V ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have hST := eq_of_isVanVleckStieltjes_same ha hγ hs.1 ht.1 hV₁ (he ▸ hV₂)
    apply hml
    funext j
    rw [← hs.2.2 j, ← ht.2.2 j, hST]
  have hdeg : V.natDegree < N :=
    (natDegree_sub_le V₁ V₂).trans_lt
      (max_lt (by have := hV₁.1; omega) (by have := hV₂.1; omega))
  have hreal (x : ℝ) : (starRingEnd ℂ) (T.eval (x : ℂ)) = T.eval (x : ℂ) :=
    stieltjesPoly_eval_conj_eq ha hγ l x
  let ρ (x : ℝ) := ((∏ k, |x - a k| ^ (γ k - 1) : ℝ) : ℂ) *
    (S.eval (x : ℂ) * T.eval (x : ℂ))
  let μ (j : Fin N) := (volume : Measure ℝ).restrict (Ioo (a j.castSucc) (a j.succ))
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j k => ∫ x : ℝ, ρ x * (x : ℂ) ^ k.val ∂μ j
  have hρ (j k : Fin N) : Integrable (fun x : ℝ => ρ x * (x : ℂ) ^ k.val) (μ j) := by
    have hC : Continuous (fun x : ℝ => (S.eval (x : ℂ) * T.eval (x : ℂ)) * (x : ℂ) ^ k.val) :=
      ((S.continuous.comp continuous_ofReal).mul (T.continuous.comp continuous_ofReal)).mul
        (continuous_ofReal.pow _)
    simpa only [ρ, μ, IntegrableOn, mul_assoc] using
      integrableOn_stieltjesWeight_factor_mul ha hγ j hC
  change stieltjesInner a γ (stieltjesProduct a γ m) (stieltjesProduct a γ l) = _
  calc
    _ = ∫ z : Fin N → ℝ, (∏ j, ρ (z j)) * (Matrix.vandermonde (fun j => (z j : ℂ))).det
        ∂Measure.pi μ := by
      rw [stieltjesInner, stieltjesBox, volume_pi, Measure.restrict_pi_pi]
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      have hIoi (j : Fin N) : Finset.Ioi j = Finset.univ.filter (fun k => j < k) := by
        ext k
        simp
      simp only [stieltjesProduct, ← show T = stieltjesPoly a γ l from rfl, map_prod, hreal,
        ← show S = stieltjesPoly a γ m from rfl, ρ, stieltjesWeight, Matrix.det_vandermonde, hIoi,
        ofReal_mul, ofReal_prod, ofReal_sub, Finset.prod_mul_distrib]
      ring
    _ = M.det := integral_prod_det_vandermonde μ ρ hρ
    _ = 0 := by
      let v : Fin N → ℂ := fun k => V.coeff k.val
      have hv : v ≠ 0 := by
        intro h
        apply hV
        ext k
        by_cases hk : k < N
        · exact congrFun h ⟨k, hk⟩
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < k), coeff_zero]
      have hVsum (x : ℝ) : V.eval (x : ℂ) = ∑ k : Fin N, v k * (x : ℂ) ^ k.val := by
        rw [Polynomial.eval_eq_sum_range' hdeg]
        exact (Fin.sum_univ_eq_sum_range (fun k : ℕ => V.coeff k * (x : ℂ) ^ k) N).symm
      have hker : Matrix.mulVec M v = 0 := by
        funext j
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
        simp_rw [← integral_mul_const]
        rw [← integral_finsetSum _ (fun k _ => (hρ j k).mul_const (v k))]
        calc
          _ = ∫ x : ℝ, ((∏ k, |x - a k| ^ (γ k - 1) : ℝ) : ℂ) * ((V₁ - V₂).eval (x : ℂ) *
                (S.eval (x : ℂ) * T.eval (x : ℂ))) ∂μ j := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            change (∑ k, ρ x * (x : ℂ) ^ (k : Fin N).val * v k) =
              ((∏ k, |x - a k| ^ (γ k - 1) : ℝ) : ℂ) *
                (V.eval (x : ℂ) * (S.eval (x : ℂ) * T.eval (x : ℂ)))
            rw [hVsum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [ρ]
            ring
          _ = 0 := integral_stieltjes_vanVleck_sub ha hγ hV₁.2.2.2 hV₂.2.2.2 j
      exact by_contra fun h => hv (Matrix.eq_zero_of_mulVec_eq_zero h hker)

/-- DLMF §31.15(iii): the products 31.15.8 have positive norm in `L²_ρ(Q)` (so they can be
normalized). -/
@[dlmf 31.15.iii]
theorem stieltjesProduct_norm_pos {N : ℕ} {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (hγ : ∀ j, 0 < γ j) (m : Fin N → ℕ) :
    0 < (stieltjesInner a γ (stieltjesProduct a γ m) (stieltjesProduct a γ m)).re := by
  classical
  let S := stieltjesPoly a γ m
  have hSm : S.Monic := (isStieltjesOfIndex_stieltjesPoly ha hγ m).1
  let F := stieltjesProduct a γ m
  let G (z : Fin N → ℝ) := ‖F z‖ ^ 2 * stieltjesWeight a γ z
  have hF : Continuous F := by
    unfold F stieltjesProduct
    exact continuous_finsetProd _ fun j _ =>
      S.continuous.comp (Complex.continuous_ofReal.comp (continuous_apply j))
  have hFn : Continuous (fun z => ‖F z‖ ^ 2) := hF.norm.pow 2
  have hInt : MeasureTheory.IntegrableOn G (stieltjesBox a) :=
    integrableOn_mul_stieltjesWeight ha hγ hFn
  have ho : IsOpen (stieltjesBox a) := isOpen_stieltjesBox a
  have hcont : ContinuousOn G (stieltjesBox a) :=
    hFn.continuousOn.mul (continuousOn_stieltjesWeight ha)
  have he (z : Fin N → ℝ) :
      F z * (starRingEnd ℂ) (F z) * (stieltjesWeight a γ z : ℂ) = (G z : ℂ) := by
    simp only [G, mul_conj, ofReal_mul, normSq_eq_norm_sq]
  simp_rw [stieltjesInner, ← show F = stieltjesProduct a γ m from rfl, he]
  let I : ℝ := ∫ z in stieltjesBox a, G z
  have hcast : (∫ z in stieltjesBox a, (G z : ℂ)) = (I : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := G)
  rw [hcast, ofReal_re]
  change 0 < ∫ z in stieltjesBox a, G z
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (stieltjesBox a)] G := by
    filter_upwards [MeasureTheory.ae_restrict_mem ho.measurableSet] with z hz
    exact mul_nonneg (sq_nonneg _) (stieltjesWeight_pos ha hz).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hInt]
  let U := stieltjesBox a ∩ G ⁻¹' Ioi (0 : ℝ)
  have hU : IsOpen U := hcont.isOpen_inter_preimage ho isOpen_Ioi
  have hx (j : Fin N) : ∃ t ∈ Ioo (a j.castSucc) (a j.succ), S.eval (t : ℂ) ≠ 0 := by
    have hgap := Set.Ioo_infinite (ha (Fin.castSucc_lt_succ (i := j)))
    obtain ⟨t, ht, hnot⟩ := hgap.exists_notMem_finset (S.roots.toFinset.image Complex.re)
    refine ⟨t, ht, fun h => hnot (Finset.mem_image.mpr ⟨(t : ℂ), ?_, ofReal_re t⟩)⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hSm.ne_zero).mpr h)
  choose x hxb hxn using hx
  have hxQ : x ∈ stieltjesBox a := fun j _ => hxb j
  have hxF : F x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hxn j)
  have hxU : x ∈ U := ⟨hxQ, mul_pos (pow_pos (norm_pos_iff.mpr hxF) _) (stieltjesWeight_pos ha hxQ)⟩
  exact (hU.measure_pos MeasureTheory.volume ⟨x, hxU⟩).trans_le
    (MeasureTheory.measure_mono fun z (hz : z ∈ U) => ⟨(show 0 < G z from hz.2).ne', hz.1⟩)

end DLMF.Heun
