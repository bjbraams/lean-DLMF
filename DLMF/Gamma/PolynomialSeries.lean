/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Basic.Digamma
public import Mathlib.Algebra.Polynomial.Derivative
import DLMF.Gamma.Basic.DigammaBridge
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Rational-function series from polynomial residues

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 2,
equations (2.30)–(2.35). The denominator is factored into distinct real roots,
none of them a natural number. The degree gap removes the non-summable `1/n` term.
-/

public noncomputable section

open Polynomial Finset

namespace DLMF.Gamma

/-- Real Gauss series with the reciprocal terms paired before summation. -/
private theorem hasSum_gauss_reciprocal {x : ℝ} (hx : ∀ n : ℕ, x ≠ -(n : ℝ)) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (x + n))
      (Real.digamma x + _root_.Real.eulerMascheroniConstant) := by
  have hxC : ∀ n : ℕ, (x : ℂ) ≠ -(n : ℂ) := by
    intro n h
    apply hx n
    simpa using congrArg Complex.re h
  have h := (Complex.summable_gaussSeries (x : ℂ)).hasSum
  have hv := Complex.digamma_eq_gaussSeries hxC
  rw [Complex.digamma_ofReal] at hv
  have heq : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n))) =
      (↑(_root_.Real.digamma x + _root_.Real.eulerMascheroniConstant) : ℂ) := by
    push_cast
    linear_combination -hv
  rw [heq] at h
  rw [Real.digamma_eq_realDigamma]
  apply Complex.hasSum_ofReal.mp
  push_cast
  simpa only [Complex.ofReal_add] using h

/-- A rational series with distinct real poles is evaluated by digamma values at the
negated poles. Duverney (2.30)–(2.35).
The polynomial factorization explicitly records all denominator roots with multiplicity one. -/
theorem hasSum_polynomial_div_of_distinct_real_roots (P Q : ℝ[X]) (hQ : Q ≠ 0)
    {m : ℕ} (a : Fin m → ℝ) (ha : Function.Injective a)
    (hfactor : Q = C Q.leadingCoeff * ∏ i : Fin m, (X - C (a i)))
    (hdegree : P.degree + 2 ≤ Q.degree)
    (hnat : ∀ i : Fin m, ∀ n : ℕ, a i ≠ (n : ℝ)) :
    (∑ i : Fin m, P.eval (a i) / Q.derivative.eval (a i)) = 0 ∧
      HasSum (fun n : ℕ => P.eval (n : ℝ) / Q.eval (n : ℝ))
        (-(∑ i : Fin m, P.eval (a i) / Q.derivative.eval (a i) *
          Real.digamma (-a i))) := by
  classical
  by_cases hP : P = 0
  · subst P
    simp
  let s : Finset (Fin m) := univ
  let c := Q.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  have hQ' : Q = C c * Lagrange.nodal s a := hfactor
  have hs : s.card = m := Fintype.card_fin m
  have hQdeg : Q.degree = (m : WithBot ℕ) := by
    rw [hQ', degree_C_mul hc, Lagrange.degree_nodal, hs]
  have hdeg : P.natDegree + 2 ≤ m := by
    rw [degree_eq_natDegree hP, hQdeg] at hdegree
    exact_mod_cast hdegree
  have hPlt : P.degree < (s.card : WithBot ℕ) := by
    rw [degree_eq_natDegree hP, hs]
    exact_mod_cast (show P.natDegree < m by omega)
  let r : Fin m → ℝ := fun i => P.eval (a i) / Q.derivative.eval (a i)
  have hderiv (i : Fin m) : Q.derivative.eval (a i) =
      c * (Lagrange.nodal (s.erase i) a).eval (a i) := by
    rw [hQ', derivative_C_mul, eval_mul, eval_C,
      Lagrange.eval_nodal_derivative_eval_node_eq (show i ∈ s from mem_univ i)]
  have hresidue (i : Fin m) : r i =
      P.eval (a i) * Lagrange.nodalWeight s a i / c := by
    change P.eval (a i) / Q.derivative.eval (a i) = _
    rw [hderiv, Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  have hcoeff : P.coeff (s.card - 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [hs]; omega)
  have hrsum : ∑ i : Fin m, r i = 0 := by
    change ∑ i ∈ s, r i = 0
    simp_rw [hresidue]
    rw [← sum_div]
    have hw (i : Fin m) : Lagrange.nodalWeight s a i =
        (∏ j ∈ s.erase i, (a i - a j))⁻¹ := by
      rw [Lagrange.nodalWeight, Finset.prod_inv_distrib]
    simp_rw [hw, ← div_eq_mul_inv]
    rw [← Lagrange.coeff_eq_sum ha.injOn hPlt, hcoeff, zero_div]
  have hpartial (n : ℕ) : P.eval (n : ℝ) / Q.eval (n : ℝ) =
      ∑ i : Fin m, r i / ((n : ℝ) - a i) := by
    have hn (i : Fin m) (_ : i ∈ s) : (n : ℝ) ≠ a i := (hnat i n).symm
    have hn' := Lagrange.eval_nodal_not_at_node hn
    have hinterp := Lagrange.eq_interpolate ha.injOn hPlt
    calc
      _ = ((Lagrange.nodal s a).eval (n : ℝ) *
            ∑ i ∈ s, Lagrange.nodalWeight s a i * ((n : ℝ) - a i)⁻¹ * P.eval (a i)) /
          (c * (Lagrange.nodal s a).eval (n : ℝ)) := by
        conv_lhs => rw [hinterp, Lagrange.eval_interpolate_not_at_node _ hn]
        rw [hQ', eval_mul, eval_C]
      _ = (∑ i ∈ s, Lagrange.nodalWeight s a i * ((n : ℝ) - a i)⁻¹ * P.eval (a i)) / c := by
        field_simp [hc, hn']
      _ = _ := by
        rw [sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [hresidue]
        ring
  have hnonpole (i : Fin m) (n : ℕ) : -a i ≠ -(n : ℝ) :=
    fun h => hnat i n (neg_injective h)
  have hseries (i : Fin m) := (hasSum_gauss_reciprocal (hnonpole i)).mul_left (-r i)
  have hsum := hasSum_sum (s := univ) (fun i _ => hseries i)
  have hterm (n : ℕ) :
      ∑ i : Fin m, -r i * (1 / ((n : ℝ) + 1) - 1 / (-a i + n)) =
        P.eval (n : ℝ) / Q.eval (n : ℝ) := by
    calc
      _ = ∑ i : Fin m, (r i / ((n : ℝ) - a i) - r i * (1 / ((n : ℝ) + 1))) := by
        refine sum_congr rfl fun i _ => ?_
        rw [neg_add_eq_sub]
        ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, hrsum, zero_mul, sub_zero, hpartial]
  have hvalue : ∑ i : Fin m, -r i * (Real.digamma (-a i) + _root_.Real.eulerMascheroniConstant) =
      -(∑ i : Fin m, r i * Real.digamma (-a i)) := by
    simp_rw [neg_mul]
    rw [sum_neg_distrib, neg_inj]
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, hrsum, zero_mul, add_zero]
  rw [hvalue] at hsum
  exact ⟨hrsum, hsum.congr_fun (fun n => (hterm n).symm)⟩

end DLMF.Gamma
