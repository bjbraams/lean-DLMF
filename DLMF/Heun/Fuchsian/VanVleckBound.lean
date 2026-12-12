/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
import DLMF.Heun.Fuchsian.SymmetricSpan
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Van Vleck count

The leading Van Vleck coefficient is fixed by the degree of the Stieltjes solution.
In the remaining coefficients, the polynomial products give joint eigenfunctions.
Their independence bounds the number of Van Vleck polynomials by the dimension of
the symmetric polynomial span.
-/

public noncomputable section

open Complex Filter Polynomial Set
open scoped BigOperators Topology

namespace DLMF.Heun

/-- All Van Vleck polynomials for a given Stieltjes degree have the same top coefficient. -/
private theorem vanVleck_coeff_top {N n : ℕ} (hN : 2 ≤ N) {a γ : Fin N → ℂ}
    (ha : Function.Injective a) {V S : ℂ[X]} (hS : IsVanVleckStieltjes a γ n V S) :
    V.coeff (N - 2) = -(n : ℂ) * ((n : ℂ) - 1 + ∑ j, γ j) := by
  classical
  let P := fuchsianPi a
  let G := fuchsianGammaPoly a γ
  have hEq : P * S.derivative.derivative + G * S.derivative + V * S = 0 := hS.2.2.2
  by_cases hn₀ : n = 0
  · have hd : S.derivative = 0 := derivative_eq_zero.mpr (hS.2.1.trans hn₀)
    rw [hd] at hEq
    simp only [derivative_zero, mul_zero, add_zero, zero_add] at hEq
    rw [(mul_eq_zero.mp hEq).resolve_right hS.2.2.1, hn₀]
    simp
  have hn₁ : 1 ≤ n := by omega
  have hPd : P.natDegree = N := by
    have hPi : P = ∏ x ∈ Finset.univ.image a, (X - C x) := by
      exact (Finset.prod_image (s := Finset.univ) (g := a) (f := fun x => X - C x) ha.injOn).symm
    rw [hPi, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_image_of_injective _ ha,
      Finset.card_univ, Fintype.card_fin]
  have hPm : P.Monic := monic_prod_X_sub_C a Finset.univ
  have hPc : P.coeff N = 1 := hPd ▸ hPm.coeff_natDegree
  let B (j : Fin N) : ℂ[X] := ∏ k ∈ Finset.univ.erase j, (X - C (a k))
  have hBd (j : Fin N) : (B j).natDegree = N - 1 := by simp [B]
  have hBc (j : Fin N) : (B j).coeff (N - 1) = 1 :=
    hBd j ▸ (monic_prod_X_sub_C a (Finset.univ.erase j)).coeff_natDegree
  have hGd : G.natDegree ≤ N - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact natDegree_mul_le.trans (by rw [natDegree_C, hBd, zero_add])
  have hGc : G.coeff (N - 1) = ∑ j, γ j := by
    change (∑ j, C (γ j) * B j).coeff _ = _
    simp only [finsetSum_coeff, coeff_C_mul, hBc, mul_one]
  have hd : S.derivative.natDegree ≤ n - 1 := by
    simpa only [hS.2.1] using natDegree_derivative_le S
  have hc : S.derivative.coeff (n - 1) = (n : ℂ) * S.coeff n := by
    rw [coeff_derivative, Nat.sub_add_cancel hn₁, Nat.cast_sub hn₁]
    ring
  have hfirst : (P * S.derivative.derivative).coeff (N - 2 + n) =
      (n : ℂ) * ((n : ℂ) - 1) * S.coeff n := by
    by_cases hn₂ : 2 ≤ n
    · have hdd : S.derivative.derivative.natDegree ≤ n - 2 := by
        have := natDegree_derivative_le S.derivative
        omega
      have hdc : S.derivative.derivative.coeff (n - 2) =
          (n : ℂ) * ((n : ℂ) - 1) * S.coeff n := by
        rw [coeff_derivative, show n - 2 + 1 = n - 1 by omega, hc, Nat.cast_sub hn₂]
        push_cast
        ring
      rw [show N - 2 + n = N + (n - 2) by omega, coeff_mul_add_eq_of_natDegree_le hPd.le hdd,
        hPc, hdc, one_mul]
    · have hn : n = 1 := by omega
      have hdd : S.derivative.derivative = 0 := derivative_eq_zero.mpr (by omega)
      simp [hn, hdd]
  have hsecond : (G * S.derivative).coeff (N - 2 + n) =
      (∑ j, γ j) * ((n : ℂ) * S.coeff n) := by
    rw [show N - 2 + n = (N - 1) + (n - 1) by omega,
      coeff_mul_add_eq_of_natDegree_le hGd hd, hGc, hc]
  have h := congrArg (fun p : ℂ[X] => p.coeff (N - 2 + n)) hEq
  simp only [coeff_add, hfirst, hsecond, coeff_mul_add_eq_of_natDegree_le hS.1 hS.2.1.le,
    coeff_zero] at h
  have hSn : S.coeff n ≠ 0 := by
    rw [← hS.2.1, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hS.2.2.1
  apply mul_right_cancel₀ hSn
  linear_combination h

/-- A nonzero complex polynomial cannot vanish on the whole real axis. -/
private theorem exists_eval_ofReal_ne_zero {S : ℂ[X]} (hS : S ≠ 0) :
    ∃ x : ℝ, S.eval (x : ℂ) ≠ 0 := by
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (S.roots.toFinset.image Complex.re)
  refine ⟨x, fun h => hx (Finset.mem_image.mpr ⟨x, ?_, ofReal_re x⟩)⟩
  exact Multiset.mem_toFinset.mpr ((mem_roots hS).mpr h)

/-- Product of evaluations of S at the prescribed real coordinates. -/
private def vanVleckPolynomialProduct {m : ℕ} (S : ℂ[X]) (z : Fin m → ℝ) : ℂ :=
  ∏ j, S.eval (z j : ℂ)

/-- Continuity of the product of polynomial evaluations. -/
private theorem continuous_vanVleckPolynomialProduct {m : ℕ} (S : ℂ[X]) :
    Continuous (vanVleckPolynomialProduct (m := m) S) :=
  continuous_finsetProd _ fun j _ => S.continuous.comp (continuous_ofReal.comp (continuous_apply j))

/-- A linear relation of the products remains a relation after applying the equation
in one coordinate. -/
private theorem relation_vanVleck_eval {N m : ℕ} {ι : Type*} [Fintype ι]
    {a γ : Fin N → ℂ} {V S : ι → ℂ[X]} (hEq : ∀ i, IsStieltjesEquation a γ (V i) (S i))
    (c : ι → ℂ)
    (hrel : ∀ z : Fin m → ℝ, ∑ i, c i * vanVleckPolynomialProduct (S i) z = 0)
    (z : Fin m → ℝ) (j : Fin m) :
    ∑ i, c i * (V i).eval (z j : ℂ) * vanVleckPolynomialProduct (S i) z = 0 := by
  let U (i : ι) := ∏ k ∈ Finset.univ.erase j, (S i).eval (z k : ℂ)
  have hU (i : ι) (x : ℝ) :
      vanVleckPolynomialProduct (S i) (Function.update z j x) =
        (S i).eval (x : ℂ) * U i := by
    unfold vanVleckPolynomialProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  let d (i : ι) := c i * U i
  let Q : ℂ[X] := ∑ i, C (d i) * S i
  have hQ : Q = 0 := by
    by_contra hn
    obtain ⟨x, hx⟩ := exists_eval_ofReal_ne_zero hn
    apply hx
    have hr := hrel (Function.update z j x)
    simp only [hU] at hr
    simp only [Q, eval_finsetSum, eval_mul, eval_C, d]
    rw [← hr]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hD₁ : ∑ i, derivative (C (d i) * S i) = 0 := by
    simpa only [Q, derivative_sum, derivative_zero] using congrArg derivative hQ
  have hD₂ : ∑ i, derivative (derivative (C (d i) * S i)) = 0 := by
    simpa only [derivative_sum, derivative_zero] using congrArg derivative hD₁
  let P := fuchsianPi a
  let G := fuchsianGammaPoly a γ
  have hinner (i : ι) :
      C (d i) * V i * S i =
        -(P * derivative (derivative (C (d i) * S i)) + G * derivative (C (d i) * S i)) := by
    have he : P * derivative (derivative (S i)) + G * derivative (S i) + V i * S i = 0 := hEq i
    simp only [derivative_mul, derivative_C, zero_mul, zero_add]
    linear_combination C (d i) * he
  have hsum : ∑ i, C (d i) * V i * S i = 0 := by
    simp_rw [hinner]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hD₁, hD₂]
    simp
  have he := congrArg (Polynomial.eval (z j : ℂ)) hsum
  simp only [eval_finsetSum, eval_mul, eval_C, eval_zero, d] at he
  rw [← he]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show vanVleckPolynomialProduct (S i) z = (S i).eval (z j : ℂ) * U i by
      simpa only [Function.update_eq_self] using hU i (z j)]
    ring

/-- A linear relation is preserved by multiplication by any fixed Van Vleck coefficient. -/
private theorem relation_vanVleck_coeff {N n : ℕ} (hN : 2 ≤ N) {ι : Type*} [Fintype ι]
    {a γ : Fin N → ℂ} (ha : Function.Injective a) {V S : ι → ℂ[X]}
    (hS : ∀ i, IsVanVleckStieltjes a γ n (V i) (S i)) (c : ι → ℂ)
    (hrel : ∀ z : Fin (N - 2) → ℝ, ∑ i, c i * vanVleckPolynomialProduct (S i) z = 0)
    (k : ℕ) (z : Fin (N - 2) → ℝ) :
    ∑ i, c i * (V i).coeff k * vanVleckPolynomialProduct (S i) z = 0 := by
  classical
  let m := N - 2
  have hdistinct (z : Fin m → ℝ) (hz : Function.Injective z) :
      ∑ i, c i * (V i).coeff k * vanVleckPolynomialProduct (S i) z = 0 := by
    let W : ℂ[X] := ∑ i, C (c i * vanVleckPolynomialProduct (S i) z) * V i
    have hdeg : W.natDegree ≤ m := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (natDegree_mul_le).trans (by simpa only [natDegree_C, zero_add] using (hS i).1)
    have htop : W.coeff m = 0 := by
      simp only [W, finsetSum_coeff, coeff_C_mul, m, vanVleck_coeff_top hN ha (hS _)]
      rw [← Finset.sum_mul, hrel z, zero_mul]
    have hroot (j : Fin m) : W.IsRoot (z j : ℂ) := by
      have h := relation_vanVleck_eval (fun i => (hS i).2.2.2) c hrel z j
      change W.eval (z j : ℂ) = 0
      simp only [W, eval_finsetSum, eval_mul, eval_C]
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => by ring
    let Q : ℂ[X] := ∏ j, (X - C (z j : ℂ))
    have hQm : Q.Monic := monic_prod_X_sub_C (fun j => (z j : ℂ)) Finset.univ
    have hQd : Q.natDegree = m := by simp [Q]
    have hdvd : Q ∣ W := Fintype.prod_dvd_of_coprime (fun i j hij =>
      isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
        (fun h => hz.ne hij (Complex.ofReal_injective h))))) (fun j => dvd_iff_isRoot.mpr (hroot j))
    have hW : W = 0 := by
      by_contra hn
      have hd' : W.natDegree < m := lt_of_le_of_ne hdeg (fun he =>
        leadingCoeff_ne_zero.mpr hn (by simpa only [← coeff_natDegree, he] using htop))
      have hQle := hQm.natDegree_le_of_dvd hn hdvd
      omega
    have h := congrArg (fun Q : ℂ[X] => Q.coeff k) hW
    simp only [W, finsetSum_coeff, coeff_C_mul, coeff_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- Distinct coordinates hold near zero after an arbitrarily small affine perturbation.
  let q (t : ℝ) (j : Fin m) := z j + t * (j.val : ℝ)
  have hq : Continuous q := continuous_pi fun i =>
    continuous_const.add (continuous_id'.mul continuous_const)
  have hnear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Injective (q t) := by
    simp only [Function.Injective, Filter.eventually_all]
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    by_cases hz : z i = z j
    · filter_upwards [self_mem_nhdsWithin] with t ht he
      have ht₀ : t ≠ 0 := ht
      have h : t * (i.val : ℝ) = t * (j.val : ℝ) :=
        add_left_cancel (by simpa only [q, hz] using he)
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ ht₀ h)
    · have hO : IsOpen {t | q t i ≠ q t j} := isOpen_ne_fun
        ((continuous_apply i).comp hq) ((continuous_apply j).comp hq)
      have hO₀ : (0 : ℝ) ∈ {t | q t i ≠ q t j} := by simpa [q] using hz
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), q t i ≠ q t j := hO.mem_nhds hO₀
      exact (hnear.filter_mono nhdsWithin_le_nhds).mono (fun _ hne he => absurd he hne)
  let A (t : ℝ) := ∑ i, c i * (V i).coeff k * vanVleckPolynomialProduct (S i) (q t)
  have hc : Continuous A := continuous_finsetSum _ fun i _ =>
    ((continuous_vanVleckPolynomialProduct (S i)).comp hq).const_mul _
  have hlim : Tendsto A (𝓝[≠] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds.congr'
    (hnear.mono fun t ht => (hdistinct (q t) ht).symm)
  have h := tendsto_nhds_unique ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) hlim
  have hq₀ : q 0 = z := funext fun _ => by simp [q]
  simpa only [A, hq₀] using h

/-- Distinct Van Vleck polynomials give independent products. -/
private theorem linearIndependent_vanVleckPolynomialProducts {N n : ℕ} (hN : 2 ≤ N)
    {ι : Type*} [Fintype ι] {a γ : Fin N → ℂ} (ha : Function.Injective a)
    {V S : ι → ℂ[X]} (hV : Function.Injective V)
    (hS : ∀ i, IsVanVleckStieltjes a γ n (V i) (S i)) :
    LinearIndependent ℂ (fun i => vanVleckPolynomialProduct (m := N - 2) (S i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let P (i : ι) := vanVleckPolynomialProduct (m := N - 2) (S i)
  have hc' (z : Fin (N - 2) → ℝ) : ∑ i, c i * P i z = 0 := by
    simpa only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc z
  have hex (i : ι) (hi : i ≠ j) : ∃ k : ℕ, (V j).coeff k ≠ (V i).coeff k := by
    by_contra! h
    exact hV.ne hi (AddMonoidAlgebra.ext (Finsupp.ext h)).symm
  let k (i : ι) := if hi : i ≠ j then (hex i hi).choose else 0
  have hk (i : ι) (hi : i ≠ j) : (V j).coeff (k i) ≠ (V i).coeff (k i) := by
    dsimp only [k]
    rw [dite_eq_left hi]
    exact (hex i hi).choose_spec
  let D (i l : ι) := (V i).coeff (k l) - (V l).coeff (k l)
  have hE (E : Finset ι) (z : Fin (N - 2) → ℝ) :
      ∑ i, c i * (∏ l ∈ E, D i l) * P i z = 0 := by
    induction E using Finset.induction_on generalizing z with
    | empty => simpa only [Finset.prod_empty, mul_one] using hc' z
    | @insert l E hnot ih =>
      have he := relation_vanVleck_coeff hN ha hS (fun i => c i * ∏ l ∈ E, D i l)
        ih (k l) z
      calc
        _ = (∑ i, c i * (∏ u ∈ E, D i u) * (V i).coeff (k l) * P i z) -
            (V l).coeff (k l) * ∑ i, c i * (∏ u ∈ E, D i u) * P i z := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.prod_insert hnot]
          dsimp only [D]
          ring
        _ = 0 := by rw [he, ih z, mul_zero, sub_zero]
  let E : Finset ι := Finset.univ.erase j
  obtain ⟨x, hx⟩ := exists_eval_ofReal_ne_zero (hS j).2.2.1
  let z : Fin (N - 2) → ℝ := fun _ => x
  have hp : P j z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => hx)
  have hnonzero : ∏ l ∈ E, D j l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l hl => sub_ne_zero.mpr (hk l (Finset.ne_of_mem_erase hl)))
  have he := hE E z
  rw [Finset.sum_eq_single j] at he
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp)).resolve_right hnonzero
  · intro l _ hl
    have hz : ∏ i ∈ E, D l i = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩) (sub_self _)
    rw [hz, mul_zero, zero_mul]
  · simp

/-- DLMF §31.15(i): for distinct `a_j` there are at most `(n+N-2 choose N-2)` Van Vleck
polynomials `V` (degree `≤ N - 2`) for which 31.15.1 has a polynomial solution of degree `n`. -/
@[dlmf 31.15.i, dlmf 31.15.E1]
theorem vanVleck_card_le {N : ℕ} (hN : 2 ≤ N) {a : Fin N → ℂ} (ha : Function.Injective a)
    (γ : Fin N → ℂ) (n : ℕ) :
    {V : ℂ[X] | ∃ S, IsVanVleckStieltjes a γ n V S}.encard ≤ ((n + N - 2).choose (N - 2) : ℕ) := by
  classical
  let Z : Set ℂ[X] := {V | ∃ S, IsVanVleckStieltjes a γ n V S}
  let m := N - 2
  let b := (n + N - 2).choose m
  change Z.encard ≤ (b : ℕ∞)
  by_contra! h
  have hbig : ((b + 1 : ℕ) : ℕ∞) ≤ Z.encard := by
    rw [Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top b)]
    exact h
  obtain ⟨V, hV, hVi⟩ := (Set.le_encard_iff_exists_fin_injective Z (b + 1)).mp hbig
  choose S hS using hV
  let L := stieltjesSymmetricSpan m n
  let : FiniteDimensional ℂ L := finiteDimensional_stieltjesSymmetricSpan m n
  let P (i : Fin (b + 1)) : L := ⟨vanVleckPolynomialProduct (S i),
    prod_polynomial_eval_mem_stieltjesSymmetricSpan _ (hS i).2.1.le⟩
  have hlin : LinearIndependent ℂ P := LinearIndependent.of_comp L.subtype
    (linearIndependent_vanVleckPolynomialProducts hN ha hVi hS)
  have hcard : b + 1 ≤ Module.finrank ℂ L := by
    simpa only [Fintype.card_fin] using hlin.fintype_card_le_finrank
  have hdim : Module.finrank ℂ L ≤ b := by
    refine (finrank_stieltjesSymmetricSpan_le m n).trans_eq ?_
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    dsimp only [b, m]
    congr 1
    omega
  omega

end DLMF.Heun
