/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Basic.Series
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# The q-Dyson constant term (DLMF §17.14.1)

* `qDysonLaurent` is the finite Laurent polynomial with integer exponent vectors.
* `qDyson_constantTerm_mul` is the polynomial identity for every complex base.
* `qDyson_constantTerm` is the quotient form at nonzero denominator products.

The proof uses the interpolation argument of Károlyi and Nagy, *A simple proof of the
Zeilberger–Bressoud q-Dyson theorem*, arXiv:1211.6484. Clearing the Laurent monomial gives a
polynomial of the total degree required by the combinatorial Nullstellensatz. The only possible
nonzero point on the grid of powers has the cumulative parameters as its exponents. The ratio
of the value to the grid differences telescopes on adjoining a last parameter. Polynomial
specialization extends the identity to bases with coincident powers.
-/

public noncomputable section

open Finset MvPolynomial MonomialOrder DLMF.QSeries
open scoped BigOperators

namespace DLMF.QHypergeometric

/-- The finite q-Dyson Laurent polynomial in `n` variables. -/
@[expose]
def qDysonLaurent (n : ℕ) (a : Fin n → ℕ) (q : ℂ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  ∏ j : Fin n, ∏ k : Fin n, if j < k then
    (∏ t ∈ range (a j), (1 - AddMonoidAlgebra.single
      (Pi.single j 1 - Pi.single k 1) (q^t))) *
    (∏ t ∈ range (a k), (1 - AddMonoidAlgebra.single
      (Pi.single k 1 - Pi.single j 1) (q^(t+1)))) else 1

/-- The defining formula of `qDysonLaurent`. -/
theorem qDysonLaurent_def (n : ℕ) (a : Fin n → ℕ) (q : ℂ) :
    qDysonLaurent n a q = ∏ j : Fin n, ∏ k : Fin n, if j < k then
        (∏ t ∈ range (a j), (1 - AddMonoidAlgebra.single
          (Pi.single j 1 - Pi.single k 1) (q^t))) *
        (∏ t ∈ range (a k), (1 - AddMonoidAlgebra.single
          (Pi.single k 1 - Pi.single j 1) (q^(t+1)))) else 1 := rfl

/-- The nonzero factors of the q-Dyson numerator force exactly one vector of grid exponents. -/
private theorem qDyson_grid_unique {n : ℕ} (a c : Fin n → ℕ)
    (hgrid : ∀ i, c i ≤ (∑ j, a j) - a i)
    (hleft : ∀ i j, i < j → ∀ t < a i, c j ≠ c i + t)
    (hright : ∀ i j, i < j → ∀ t < a j, c i ≠ c j + (t + 1)) :
    ∀ i, c i = ∑ j ∈ Finset.Iio i, a j := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ n =>
    let σ := Tuple.sort c
    have hmono := Tuple.monotone_sort c
    have hstable := Tuple.isStable_sort c
    let error (i : Fin (n + 1)) : ℤ :=
      (c (σ i) : ℤ) - ∑ j ∈ Finset.Iio i, (a (σ j) : ℤ)
    have hpref (i : Fin n) :
        (∑ j ∈ Finset.Iio i.succ, (a (σ j) : ℤ)) =
          (∑ j ∈ Finset.Iio i.castSucc, (a (σ j) : ℤ)) + a (σ i.castSucc) := by
      have he : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
        ext j
        simp only [mem_Iio, mem_insert]
        rw [← Fin.val_inj]
        simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [he, sum_insert (by simp), add_comm]
    have hstep (i : Fin n) :
        c (σ i.castSucc) + a (σ i.castSucc) ≤ c (σ i.succ) ∧
          (σ i.succ < σ i.castSucc → c (σ i.castSucc) + a (σ i.castSucc) < c (σ i.succ)) := by
      have hi : i.castSucc < i.succ := by exact Nat.lt_succ_self _
      have hc : c (σ i.castSucc) ≤ c (σ i.succ) := hmono hi.le
      have hσ : σ i.castSucc ≠ σ i.succ := σ.injective.ne hi.ne
      have hlt : σ i.succ < σ i.castSucc →
          c (σ i.castSucc) + a (σ i.castSucc) < c (σ i.succ) := by
        intro hdesc
        have hcs : c (σ i.castSucc) < c (σ i.succ) :=
          lt_of_le_of_ne hc fun he => hdesc.not_ge (hstable hi.le he)
        by_contra! hle
        let t := c (σ i.succ) - c (σ i.castSucc) - 1
        have ht : t < a (σ i.castSucc) := by dsimp [t]; omega
        exact hright _ _ hdesc t ht (by dsimp [t]; omega)
      refine ⟨?_, hlt⟩
      rcases lt_or_gt_of_ne hσ with hinc | hdesc
      · by_contra! hlt'
        let t := c (σ i.succ) - c (σ i.castSucc)
        exact hleft _ _ hinc t (by dsimp [t]; omega) (by dsimp [t]; omega)
      · exact (hlt hdesc).le
    have herror : Monotone error := by
      rw [Fin.monotone_iff_le_succ]
      intro i
      simp only [error, hpref]
      have h₀ : (c (σ i.castSucc) : ℤ) + a (σ i.castSucc) ≤ c (σ i.succ) :=
        by exact_mod_cast (hstep i).1
      omega
    have hzero : 0 ≤ error 0 := by
      have he : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext j; simp
      simp [error, he]
    have hlast : error (Fin.last n) ≤ 0 := by
      have he : Finset.Iio (Fin.last n) = Finset.univ.erase (Fin.last n) := by
        ext j
        simp only [mem_Iio, mem_erase, mem_univ, and_true]
        exact ⟨ne_of_lt, fun h => lt_of_le_of_ne (Fin.le_last _) h⟩
      have hsum : (∑ j : Fin (n + 1), a (σ j)) = ∑ j, a j := Equiv.sum_comp σ a
      have htot := Finset.sum_erase_add (s := Finset.univ)
        (fun j => a (σ j)) (Finset.mem_univ (Fin.last n))
      rw [← he, hsum] at htot
      have h := hgrid (σ (Fin.last n))
      simp only [error, sub_nonpos]
      exact_mod_cast (show c (σ (Fin.last n)) ≤ ∑ j ∈ Finset.Iio (Fin.last n), a (σ j) by omega)
    have heq (i : Fin (n + 1)) : error i = 0 :=
      le_antisymm (le_trans (herror (Fin.le_last i)) hlast)
        (le_trans hzero (herror (Fin.zero_le i)))
    have hσ : σ = 1 := by
      apply (Equiv.Perm.monotone_iff σ).mp
      apply StrictMono.monotone
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      by_contra! h
      have hlt : σ i.succ < σ i.castSucc := lt_of_le_of_ne h
        (σ.injective.ne (fun he => (Nat.lt_succ_self i.val).ne.symm (congrArg Fin.val he)))
      have hstrict : error i.castSucc < error i.succ := by
        simp only [error, hpref]
        have h₀ : (c (σ i.castSucc) : ℤ) + a (σ i.castSucc) < c (σ i.succ) :=
          by exact_mod_cast (hstep i).2 hlt
        omega
      rw [heq, heq] at hstrict
      exact (lt_irrefl (0 : ℤ)) hstrict
    intro i
    have h := heq i
    simp only [error, hσ, Equiv.Perm.one_apply, sub_eq_zero] at h
    exact_mod_cast h

/-- The selected coefficient of a polynomial supported at one grid point under evaluation. -/
private theorem coeff_eq_eval_div_gridProduct {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (d : Fin n →₀ ℕ) (S : Fin n → Finset ℂ) (x : Fin n → ℂ)
    (hdeg : P.totalDegree ≤ d.degree) (hcard : ∀ i, (S i).card = d i + 1)
    (hx : ∀ i, x i ∈ S i)
    (hvanish : ∀ y : Fin n → ℂ, (∀ i, y i ∈ S i) → y ≠ x → eval y P = 0) :
    P.coeff d = eval x P / (∏ i, ∏ r ∈ (S i).erase (x i), (x i - r)) := by
  classical
  let Q (i : Fin n) : MvPolynomial (Fin n) ℂ :=
    ∏ r ∈ (S i).erase (x i), (X i - C r)
  let W := ∏ i, Q i
  let D := ∏ i, ∏ r ∈ (S i).erase (x i), (x i - r)
  have heval (y : Fin n → ℂ) : eval y W = ∏ i, ∏ r ∈ (S i).erase (x i), (y i - r) := by
    simp only [W, Q, map_prod, map_sub, eval_X, eval_C]
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun r hr => sub_ne_zero.mpr (Finset.mem_erase.mp hr).1.symm
  have hmonic (i : Fin n) : degLex.Monic (Q i) :=
    Monic.prod fun r _ => degLex.monic_X_sub_C i r
  have hdQ (i : Fin n) : degLex.degree (Q i) = Finsupp.single i (d i) := by
    unfold Q
    rw [degree_prod_of_regular]
    · simp [degLex.degree_X_sub_C, Finset.card_erase_of_mem (hx i), hcard]
    · exact fun r _ => by rw [degLex.monic_X_sub_C]; exact isRegular_one
  have hdW : degLex.degree W = d := by
    unfold W
    rw [degree_prod_of_regular]
    · simp_rw [hdQ]
      ext i
      simp
    · exact fun i _ => by rw [hmonic i]; exact isRegular_one
  have hcW : W.coeff d = 1 := by
    rw [← hdW]
    exact Monic.prod (fun i _ => hmonic i)
  have hdegW : W.totalDegree = d.degree := by rw [← degree_degLexDegree, hdW]
  let c := eval x P / D
  set R := P - C c * W with hR
  have hdegR : R.totalDegree ≤ d.degree := by
    refine (totalDegree_sub _ _).trans (max_le hdeg ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, hdegW, zero_add])
  have hvanR (y : Fin n → ℂ) (hy : ∀ i, y i ∈ S i) : eval y R = 0 := by
    rw [hR, map_sub, map_mul, eval_C, heval]
    by_cases h : y = x
    · subst y
      change eval x P - (eval x P / D) * D = 0
      rw [div_mul_cancel₀ _ hD, sub_self]
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
        by_contra! h'
        exact h (funext h')
      have hz : ∏ r ∈ (S i).erase (x i), (y i - r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, hy i⟩) (sub_self _)
      rw [hvanish y hy h, Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero, sub_zero]
  have hcR : R.coeff d = 0 := by
    by_contra h
    have hl := le_totalDegree (mem_support_iff.mpr h)
    obtain ⟨y, hy, hne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero R d h
      (le_antisymm hdegR hl) S (fun i => by rw [hcard]; exact Nat.lt_succ_self _)
    exact hne (hvanR y hy)
  rw [hR, coeff_sub, coeff_C_mul, hcW, mul_one, sub_eq_zero] at hcR
  exact hcR

/-- The numerator polynomial after clearing all Laurent monomial denominators. -/
private def qDysonPolynomial {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → ℕ) (q : R) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j then
    (∏ t ∈ range (a i), (X j - C (q^t) * X i)) *
    (∏ t ∈ range (a j), (X i - C (q^(t + 1)) * X j)) else 1

/-- The exponent vector of the monomial used to clear the Laurent denominator. -/
private def qDysonDegree {n : ℕ} (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (∑ j, a j) - a i)

/-- Each ordered distinct pair occurs once when the pairs with `i < j` are symmetrized. -/
private theorem sum_qDyson_pairs {n : ℕ} {M : Type*} [AddCommMonoid M] (w : Fin n → Fin n → M) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then w i j + w j i else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else w i j := by
  have hw (i j : Fin n) : (if i < j then w i j + w j i else 0) =
      (if i < j then w i j else 0) + (if i < j then w j i else 0) := by
    split_ifs <;> simp
  simp_rw [hw, sum_add_distrib]
  rw [sum_comm (f := fun i j : Fin n => if i < j then w j i else 0), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.not_gt, hij.ne]
  · simp
  · simp [hji, hji.not_gt, hji.ne.symm]

/-- The denominator exponents add up to the number of linear factors in the numerator. -/
private theorem qDysonPolynomial_totalDegree_le {n : ℕ} (a : Fin n → ℕ) (q : ℂ) :
    (qDysonPolynomial a q).totalDegree ≤ (qDysonDegree a).degree := by
  have hlin (i j : Fin n) (r : ℂ) : (X i - C r * X j : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_)) <;> simp
  have hprod (i j : Fin n) (r : ℕ → ℂ) (k : ℕ) :
      (∏ t ∈ range k, (X i - C (r t) * X j) : MvPolynomial (Fin n) ℂ).totalDegree ≤ k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ _t ∈ range k, 1 := sum_le_sum fun t _ => hlin _ _ _
         _ = k := by simp
  unfold qDysonPolynomial
  apply le_trans (b := ∑ i : Fin n, ∑ j : Fin n, if i < j then a j + a i else 0)
  · refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ =>
      (totalDegree_finsetProd _ _).trans (sum_le_sum (fun j _ => ?_)))
    split_ifs
    · rw [add_comm]
      exact (totalDegree_mul _ _).trans (add_le_add (hprod _ _ _ _) (hprod _ _ _ _))
    · exact totalDegree_one.le
  · rw [sum_qDyson_pairs (fun i j => a j), Finsupp.degree_eq_sum]
    refine sum_le_sum fun i _ => ?_
    change (∑ j : Fin n, if i = j then 0 else a j) ≤ (∑ j, a j) - a i
    have hi := sum_erase_add (s := Finset.univ) a (Finset.mem_univ i)
    have he := sum_erase_add (s := Finset.univ) (fun j => if i = j then 0 else a j) (mem_univ i)
    simp only [ite_true, add_zero] at he
    rw [← he, ← hi, Nat.add_sub_cancel]
    refine sum_le_sum fun j hj => ?_
    have hj' := (Finset.mem_erase.mp hj).1
    simp [hj'.symm]

/-- Cast multivariate polynomial exponents to Laurent exponents. -/
private def qDysonExponentCast (n : ℕ) : (Fin n →₀ ℕ) →+ (Fin n → ℤ) where
  toFun := fun f i => (f i : ℤ)
  map_zero' := by ext i; simp
  map_add' := by intros; ext i; simp

/-- The exponent cast preserves coefficients since it is injective. -/
private theorem injective_qDysonExponentCast (n : ℕ) :
    Function.Injective (qDysonExponentCast n) := by
  intro f g h
  ext i
  have hi := congrFun h i
  change (f i : ℤ) = (g i : ℤ) at hi
  exact_mod_cast hi

/-- A coefficient at the denominator exponent is the Laurent constant term. -/
private theorem qDyson_coeff_eq_constantTerm {n : ℕ} (a : Fin n → ℕ) (q : ℂ) :
    (qDysonPolynomial a q).coeff (qDysonDegree a) = (qDysonLaurent n a q).coeff 0 := by
  let e (i : Fin n) := (Pi.single i 1 : Fin n → ℤ)
  let M := AddMonoidAlgebra.mapDomainRingHom ℂ (qDysonExponentCast n)
  have he (i : Fin n) : qDysonExponentCast n (Finsupp.single i 1) = e i := by
    funext j
    change ((Finsupp.single i 1 j : ℕ) : ℤ) = (Pi.single i (1 : ℤ) : Fin n → ℤ) j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  have hX (i : Fin n) : M (X i) = AddMonoidAlgebra.single (e i) 1 := by
    change AddMonoidAlgebra.mapDomain (qDysonExponentCast n)
      (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : ℂ)) = _
    rw [AddMonoidAlgebra.mapDomain_single, he]
  have hC (r : ℂ) : M (C r) = AddMonoidAlgebra.single 0 r := by
    change AddMonoidAlgebra.mapDomain (qDysonExponentCast n) (AddMonoidAlgebra.single 0 r) = _
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  let linear (i j : Fin n) (c : ℂ) := 1 - AddMonoidAlgebra.single (e i - e j) c
  have hlin (i j : Fin n) (r : ℂ) : M (X j - C r * X i) =
      AddMonoidAlgebra.single (e j) 1 * linear i j r := by
    dsimp only [linear]
    rw [map_sub, map_mul, hX, hC, hX, mul_sub]
    simp only [AddMonoidAlgebra.single_mul_single, mul_one, one_mul, zero_add]
    rw [show e j + (e i - e j) = e i by abel]
  let power (i j : Fin n) : Fin n → ℤ := a j • e i + a i • e j
  let L (i j : Fin n) := (∏ t ∈ range (a i), linear i j (q^t)) *
    (∏ t ∈ range (a j), linear j i (q^(t + 1)))
  have hpair (i j : Fin n) :
      M ((∏ t ∈ range (a i), (X j - C (q^t) * X i)) *
        (∏ t ∈ range (a j), (X i - C (q^(t + 1)) * X j))) =
          AddMonoidAlgebra.single (power i j) 1 * L i j := by
    simp only [map_mul, map_prod, hlin, prod_mul_distrib, prod_const, card_range,
      AddMonoidAlgebra.single_pow, one_pow, power, L]
    rw [show AddMonoidAlgebra.single (a j • e i + a i • e j) (1 : ℂ) =
      AddMonoidAlgebra.single (a j • e i) 1 * AddMonoidAlgebra.single (a i • e j) 1 by simp]
    ac_rfl
  have hP : M (qDysonPolynomial a q) =
      (∏ i : Fin n, ∏ j : Fin n, AddMonoidAlgebra.single (if i < j then power i j else 0) 1) *
        qDysonLaurent n a q := by
    simp only [qDysonPolynomial, qDysonLaurent, ← prod_mul_distrib, map_prod]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, hpair, L, linear, e]
    · simp [hij, ← AddMonoidAlgebra.one_def]
  have hpow : (∑ i : Fin n, ∑ j : Fin n, if i < j then power i j else 0) =
      qDysonExponentCast n (qDysonDegree a) := by
    dsimp only [power]
    rw [sum_qDyson_pairs (fun i j => a j • e i)]
    ext i
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · change (∑ j : Fin n, _ ) = (((∑ j, a j) - a i : ℕ) : ℤ)
      have hi := sum_erase_add (s := Finset.univ) a (Finset.mem_univ i)
      rw [← hi, Nat.add_sub_cancel]
      push_cast
      have he := sum_erase_add (s := Finset.univ) (fun j => (if i = j then 0 else a j • e i) i)
        (mem_univ i)
      simp only [ite_true, Pi.zero_apply, add_zero] at he
      rw [← he]
      refine sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_erase.mp hj).1
      simp [hj'.symm, e]
    · intro j _ hj
      apply sum_eq_zero
      intro k _
      split_ifs <;> simp [e, hj.symm]
    · simp
  have hmap : (M (qDysonPolynomial a q)).coeff (qDysonExponentCast n (qDysonDegree a)) =
      (qDysonPolynomial a q).coeff (qDysonDegree a) :=
    Finsupp.mapDomain_apply_of_injective (injective_qDysonExponentCast n) _ _
  rw [hP] at hmap
  simp_rw [AddMonoidAlgebra.prod_single, prod_const_one] at hmap
  rw [hpow] at hmap
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := 0), one_mul] at hmap
  · exact hmap.symm
  · simp

/-- The nonvanishing grid point records the proper prefix sum at each coordinate. -/
private def qDysonPrefix {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℕ := ∑ j ∈ Finset.Iio i, a j

/-- The cumulative exponents are in their respective evaluation grids. -/
private theorem qDysonPrefix_le {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    qDysonPrefix a i ≤ qDysonDegree a i := by
  change (∑ j ∈ Finset.Iio i, a j) ≤ (∑ j, a j) - a i
  have hi := sum_erase_add (s := Finset.univ) a (Finset.mem_univ i)
  rw [← hi, Nat.add_sub_cancel]
  exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_erase.mpr ⟨(mem_Iio.mp hj).ne, mem_univ j⟩)
    (fun _ _ _ => Nat.zero_le _)

/-- Evaluate the numerator at the grid point certified by the nonzero factors. -/
private theorem qDyson_eval_nonzero {n : ℕ} (a c : Fin n → ℕ) (q : ℂ)
    (hc : ∀ i, c i ≤ qDysonDegree a i)
    (hne : eval (fun i => q^(c i)) (qDysonPolynomial a q) ≠ 0) :
    ∀ i, c i = qDysonPrefix a i := by
  simp only [qDysonPolynomial, map_prod, apply_ite (eval (fun i => q^(c i))), map_mul,
    map_sub, eval_C, eval_X, map_one] at hne
  have hp (i j : Fin n) (hij : i < j) :
      (∏ t ∈ range (a i), (q^(c j) - q^t * q^(c i))) ≠ 0 ∧
      (∏ t ∈ range (a j), (q^(c i) - q^(t + 1) * q^(c j))) ≠ 0 := by
    have h := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hne i (mem_univ i)) j
      (mem_univ j)
    rw [ite_eq_left hij] at h
    exact mul_ne_zero_iff.mp h
  apply qDyson_grid_unique a c hc
  · intro i j hij t ht h
    have hn := Finset.prod_ne_zero_iff.mp (hp i j hij).1 t (mem_range.mpr ht)
    rw [h, pow_add, mul_comm (q ^ (c i)), sub_self] at hn
    exact hn rfl
  · intro i j hij t ht h
    have hn := Finset.prod_ne_zero_iff.mp (hp i j hij).2 t (mem_range.mpr ht)
    rw [h, pow_add, mul_comm (q ^ (c j)), sub_self] at hn
    exact hn rfl

/-- The q-Dyson Laurent coefficient is an evaluation divided by the product of grid differences. -/
private theorem qDyson_constantTerm_eq_gridQuotient {n : ℕ} (a : Fin n → ℕ) (q : ℂ)
    (hq : Function.Injective (fun k : ℕ => q^k)) :
    (qDysonLaurent n a q).coeff 0 =
      eval (fun i => q^(qDysonPrefix a i)) (qDysonPolynomial a q) /
        (∏ i : Fin n, ∏ t ∈ (range (qDysonDegree a i + 1)).erase (qDysonPrefix a i),
          (q^(qDysonPrefix a i) - q^t)) := by
  rw [← qDyson_coeff_eq_constantTerm]
  let S (i : Fin n) := (range (qDysonDegree a i + 1)).image (fun t => q^t)
  let x (i : Fin n) := q^(qDysonPrefix a i)
  have hcard (i : Fin n) : (S i).card = qDysonDegree a i + 1 := by
    simp [S, Finset.card_image_of_injective, hq]
  have hx (i : Fin n) : x i ∈ S i :=
    mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le (qDysonPrefix_le a i)), rfl⟩
  have hvanish (y : Fin n → ℂ) (hy : ∀ i, y i ∈ S i) (hxy : y ≠ x) :
      eval y (qDysonPolynomial a q) = 0 := by
    by_contra heval
    choose c hc he using fun i => mem_image.mp (hy i)
    have he' : (fun i => q^(c i)) = y := funext he
    rw [← he'] at heval
    have hprefix := qDyson_eval_nonzero a c q (fun i => Nat.le_of_lt_succ (mem_range.mp (hc i)))
      heval
    apply hxy
    funext i
    rw [← he i, hprefix i]
  rw [coeff_eq_eval_div_gridProduct _ _ S x (qDysonPolynomial_totalDegree_le a q) hcard hx hvanish]
  congr 1
  apply prod_congr rfl
  intro i _
  simp only [S, x, ← Finset.image_erase hq, Finset.prod_image hq.injOn]

/-- The earlier prefix sums are unchanged when the last variable is removed. -/
private theorem qDysonPrefix_castSucc {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin n) :
    qDysonPrefix a i.castSucc = qDysonPrefix (fun j => a j.castSucc) i := by
  simp only [qDysonPrefix, ← Fin.map_castSuccEmb_Iio, sum_map, Fin.castSuccEmb_apply]

/-- The prefix at the last variable is the total degree parameter of the preceding variables. -/
private theorem qDysonPrefix_last {n : ℕ} (a : Fin (n + 1) → ℕ) :
    qDysonPrefix a (Fin.last n) = ∑ i : Fin n, a i.castSucc := by
  have he : Finset.Iio (Fin.last n) = Finset.univ.erase (Fin.last n) := by
    ext j
    simp only [mem_Iio, mem_erase, mem_univ, and_true]
    exact ⟨ne_of_lt, fun h => lt_of_le_of_ne (Fin.le_last _) h⟩
  have hs := sum_erase_add (s := Finset.univ) a (mem_univ (Fin.last n))
  rw [← he, Fin.sum_univ_castSucc, add_left_inj] at hs
  exact hs

/-- A prefix advances by the parameter at its current position. -/
private theorem qDysonPrefix_succ {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin n) :
    qDysonPrefix a i.succ = qDysonPrefix a i.castSucc + a i.castSucc := by
  have he : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
    ext j
    simp only [mem_Iio, mem_insert]
    rw [← Fin.val_inj]
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [qDysonPrefix, qDysonPrefix, he, sum_insert (by simp), add_comm]

/-- Consecutive prefix blocks partition the range up to the total parameter. -/
private theorem qDyson_product_prefix_blocks {n : ℕ} {M : Type*} [CommMonoid M]
    (a : Fin n → ℕ) (f : ℕ → M) :
    (∏ i : Fin n, ∏ t ∈ range (a i), f (qDysonPrefix a i + t)) =
      ∏ t ∈ range (∑ i, a i), f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, prod_range_add, qDysonPrefix_last]
    simp_rw [qDysonPrefix_castSucc]
    rw [ih (fun i : Fin n => a i.castSucc)]

/-- Separating the pairs involving the last variable from earlier pairs. -/
private theorem qDyson_product_pairs_castSucc {n : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin (n + 1) → Fin (n + 1) → M) :
    (∏ i, ∏ j, if i < j then f i j else 1) =
      (∏ i : Fin n, ∏ j : Fin n, if i < j then f i.castSucc j.castSucc else 1) *
        ∏ i : Fin n, f i.castSucc (Fin.last n) := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j, if Fin.last n < j then f (Fin.last n) j else 1) = 1 := by
    simp only [not_lt_of_ge (Fin.le_last _), ↓reduceIte, prod_const_one]
  rw [hlast, mul_one, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  have hi : i.castSucc < Fin.last n := i.isLt
  simp [hi]

/-- Separate new factors when the upper end of a grid with one omitted point increases. -/
private theorem qDyson_erase_range_add {M : Type*} [CommMonoid M] (f : ℕ → M)
    {N c : ℕ} (k : ℕ) (hc : c ≤ N) :
    (∏ t ∈ (range (N + k + 1)).erase c, f t) =
      (∏ t ∈ (range (N + 1)).erase c, f t) * (∏ t ∈ range k, f (N + 1 + t)) := by
  let S := (range (N + 1)).erase c
  let T := (range k).image (fun t => N + 1 + t)
  have hT (t : ℕ) : t ∈ T ↔ N + 1 ≤ t ∧ t < N + k + 1 := by
    simp only [T, mem_image, mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩
      omega
    · intro h
      exact ⟨t - (N + 1), by omega, by omega⟩
  have hdis : Disjoint S T := Finset.disjoint_left.mpr fun t hs ht => by
    have hl := mem_range.mp (mem_erase.mp hs).2
    have hg := (hT t).mp ht
    omega
  have he : (range (N + k + 1)).erase c = S ∪ T := by
    ext t
    simp only [S, mem_erase, mem_range, mem_union, hT]
    omega
  rw [he, prod_union hdis]
  congr 1
  exact prod_image (fun _ _ _ _ h => Nat.add_left_cancel h)

/-- The selected numerator value from polynomial interpolation. -/
private def qDysonNumerator {n : ℕ} (a : Fin n → ℕ) (q : ℂ) : ℂ :=
  eval (fun i => q^(qDysonPrefix a i)) (qDysonPolynomial a q)

/-- The product of differences used at the selected point. -/
private def qDysonDenominator {n : ℕ} (a : Fin n → ℕ) (q : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ t ∈ (range (qDysonDegree a i + 1)).erase (qDysonPrefix a i),
    (q^(qDysonPrefix a i) - q^t)

/-- The added numerator factors are the last-coordinate grid differences and a shifted product. -/
private theorem qDysonNumerator_castSucc {n : ℕ} (a : Fin (n + 1) → ℕ) (q : ℂ) :
    let b (i : Fin n) := a i.castSucc
    let S := ∑ i, b i
    let B := a (Fin.last n)
    qDysonNumerator a q = qDysonNumerator b q * (∏ t ∈ range S, (q^S - q^t)) *
      ∏ i : Fin n, ∏ t ∈ range B, (q^(qDysonPrefix b i) - q^(t + 1) * q^S) := by
  intro b S B
  simp only [qDysonNumerator, qDysonPolynomial, map_prod, apply_ite (eval _), map_mul,
    map_sub, eval_C, eval_X, map_one]
  rw [qDyson_product_pairs_castSucc]
  simp_rw [qDysonPrefix_last, qDysonPrefix_castSucc]
  rw [prod_mul_distrib, ← mul_assoc]
  have he : (∏ i : Fin n, ∏ t ∈ range (a i.castSucc), (q^S - q^t * q^(qDysonPrefix b i))) =
      ∏ t ∈ range S, (q^S - q^t) := by
    rw [← qDyson_product_prefix_blocks b (fun t => q^S - q^t)]
    apply prod_congr rfl fun i _ => prod_congr rfl fun t _ => ?_
    rw [pow_add, mul_comm (q^t)]
  rw [he]

/-- Each earlier coordinate gains exactly the last parameter in its grid bound. -/
private theorem qDysonDegree_castSucc {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin n) :
    qDysonDegree a i.castSucc =
      qDysonDegree (fun j : Fin n => a j.castSucc) i + a (Fin.last n) := by
  change (∑ j, a j) - a i.castSucc = (∑ j : Fin n, a j.castSucc) - a i.castSucc + a (Fin.last n)
  rw [Fin.sum_univ_castSucc]
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin n => a j.castSucc)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

/-- The grid denominator extends each earlier grid and multiplies by the new last grid. -/
private theorem qDysonDenominator_castSucc {n : ℕ} (a : Fin (n + 1) → ℕ) (q : ℂ) :
    let b (i : Fin n) := a i.castSucc
    let S := ∑ i, b i
    let B := a (Fin.last n)
    qDysonDenominator a q = qDysonDenominator b q * (∏ t ∈ range S, (q^S - q^t)) *
      ∏ i : Fin n, ∏ t ∈ range B, (q^(qDysonPrefix b i) - q^(qDysonDegree b i + 1 + t)) := by
  intro b S B
  unfold qDysonDenominator
  rw [Fin.prod_univ_castSucc, qDysonPrefix_last]
  have hlast : qDysonDegree a (Fin.last n) = S := by
    change (∑ i, a i) - a (Fin.last n) = S
    rw [Fin.sum_univ_castSucc, Nat.add_sub_cancel]
  rw [hlast, range_add_one, erase_insert (by simp)]
  have hfac (i : Fin n) :
      (∏ t ∈ (range (qDysonDegree a i.castSucc + 1)).erase (qDysonPrefix a i.castSucc),
        (q^(qDysonPrefix a i.castSucc) - q^t)) =
      (∏ t ∈ (range (qDysonDegree b i + 1)).erase (qDysonPrefix b i),
        (q^(qDysonPrefix b i) - q^t)) *
        ∏ t ∈ range B, (q^(qDysonPrefix b i) - q^(qDysonDegree b i + 1 + t)) := by
    rw [qDysonPrefix_castSucc, qDysonDegree_castSucc]
    exact qDyson_erase_range_add _ B (qDysonPrefix_le b i)
  simp_rw [hfac, prod_mul_distrib]
  ac_rfl

/-- The extra factors telescope from consecutive prefix sums, without dividing by any factor. -/
private theorem qDyson_extraFactors {n : ℕ} (a : Fin (n + 1) → ℕ) (q : ℂ) :
    let b (i : Fin n) := a i.castSucc
    let S := ∑ i, b i
    let B := a (Fin.last n)
    (∏ i : Fin n, ∏ t ∈ range B, (q^(qDysonPrefix b i) - q^(t + 1) * q^S)) *
        qPochhammer q q B =
      (∏ i : Fin n, ∏ t ∈ range B, (q^(qDysonPrefix b i) - q^(qDysonDegree b i + 1 + t))) *
        qPochhammer (q * q^S) q B := by
  intro b S B
  let F (c : ℕ) := ∏ t ∈ range B, (1 - q^(S - c + 1 + t))
  have hprefix (i : Fin n) : qDysonPrefix b i + b i ≤ S := by
    have hb := Finset.single_le_sum (s := Finset.univ) (f := b)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hp : qDysonPrefix b i ≤ S - b i := qDysonPrefix_le b i
    omega
  have hnum (i : Fin n) :
      (∏ t ∈ range B, (q^(qDysonPrefix b i) - q^(t + 1) * q^S)) =
        (∏ _t ∈ range B, q^(qDysonPrefix b i)) * F (qDysonPrefix b i) := by
    rw [show F (qDysonPrefix b i) = _ from rfl, ← prod_mul_distrib]
    refine prod_congr rfl fun t _ => ?_
    rw [mul_sub, mul_one, ← pow_add, ← pow_add]
    congr 2
    have := hprefix i
    omega
  have hden (i : Fin n) :
      (∏ t ∈ range B, (q^(qDysonPrefix b i) - q^(qDysonDegree b i + 1 + t))) =
        (∏ _t ∈ range B, q^(qDysonPrefix b i)) * F (qDysonPrefix a i.succ) := by
    rw [show F (qDysonPrefix a i.succ) = _ from rfl, ← prod_mul_distrib]
    refine prod_congr rfl fun t _ => ?_
    rw [mul_sub, mul_one, ← pow_add, qDysonPrefix_succ, qDysonPrefix_castSucc]
    congr 2
    change S - b i + 1 + t = qDysonPrefix b i + (S - (qDysonPrefix b i + b i) + 1 + t)
    have := hprefix i
    omega
  have h0 : F 0 = qPochhammer (q * q^S) q B := by
    rw [qPochhammer_eq_prod]
    refine prod_congr rfl fun t _ => ?_
    simp only [Nat.sub_zero, pow_add, pow_one]
    ring
  have hS : F S = qPochhammer q q B := by
    rw [qPochhammer_eq_prod]
    refine prod_congr rfl fun t _ => ?_
    simp [pow_add]
  have htel : (∏ i : Fin n, F (qDysonPrefix b i)) * F S =
      (∏ i : Fin n, F (qDysonPrefix a i.succ)) * F 0 := by
    calc
      _ = ∏ j : Fin (n + 1), F (qDysonPrefix a j) := by
        rw [Fin.prod_univ_castSucc, qDysonPrefix_last]
        simp_rw [qDysonPrefix_castSucc]
        rfl
      _ = _ := by
        rw [Fin.prod_univ_succ, mul_comm, show qDysonPrefix a 0 = 0 by
          unfold qDysonPrefix
          have he : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext j; simp
          rw [he, sum_empty]]
  simp_rw [hnum, hden, prod_mul_distrib]
  rw [mul_assoc, mul_assoc, ← h0, ← hS, htel]

/-- The normalized grid value obeys the q-multinomial recurrence. -/
private theorem qDysonNumerator_mul {n : ℕ} (a : Fin n → ℕ) (q : ℂ) :
    qDysonNumerator a q * (∏ i, qPochhammer q q (a i)) =
      qDysonDenominator a q * qPochhammer q q (∑ i, a i) := by
  induction n with
  | zero => simp [qDysonNumerator, qDysonDenominator, qDysonPolynomial]
  | succ n ih =>
    rw [qDysonNumerator_castSucc, qDysonDenominator_castSucc, Fin.prod_univ_castSucc,
      Fin.sum_univ_castSucc]
    dsimp only
    let b (i : Fin n) := a i.castSucc
    let S := ∑ i, b i
    let B := a (Fin.last n)
    let last := ∏ t ∈ range S, (q^S - q^t)
    let num := ∏ i : Fin n, ∏ t ∈ range B, (q^(qDysonPrefix b i) - q^(t + 1) * q^S)
    let den := ∏ i : Fin n, ∏ t ∈ range B, (q^(qDysonPrefix b i) - q^(qDysonDegree b i + 1 + t))
    change qDysonNumerator b q * last * num * ((∏ i, qPochhammer q q (b i)) * qPochhammer q q B) =
      qDysonDenominator b q * last * den * qPochhammer q q (S + B)
    have h := qDyson_extraFactors a q
    change num * qPochhammer q q B = den * qPochhammer (q * q^S) q B at h
    calc
      _ = (qDysonNumerator b q * ∏ i, qPochhammer q q (b i)) * last *
          (num * qPochhammer q q B) := by ac_rfl
      _ = _ := by rw [ih b, h, qPochhammer_add]; ac_rfl

/-- The normalized grid value gives the constant term when the powers of `q` are distinct. -/
private theorem qDyson_constantTerm_mul_of_pow_injective {n : ℕ} (a : Fin n → ℕ) (q : ℂ)
    (hq : Function.Injective (fun k : ℕ => q^k)) :
    (qDysonLaurent n a q).coeff 0 * (∏ i, qPochhammer q q (a i)) =
      qPochhammer q q (∑ i, a i) := by
  have hden : qDysonDenominator a q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    exact sub_ne_zero.mpr (hq.ne (Finset.mem_erase.mp ht).1.symm)
  rw [qDyson_constantTerm_eq_gridQuotient a q hq]
  change qDysonNumerator a q / qDysonDenominator a q * (∏ i, qPochhammer q q (a i)) = _
  rw [div_mul_eq_mul_div, div_eq_iff hden, mul_comm _ (qDysonDenominator a q)]
  exact qDysonNumerator_mul a q

/-- Polynomial form of the q-Dyson identity, valid even at roots of unity. -/
@[dlmf 17.14.E1]
theorem qDyson_constantTerm_mul (n : ℕ) (a : Fin n → ℕ) (q : ℂ) :
    (qDysonLaurent n a q).coeff 0 * (∏ i, qPochhammer q q (a i)) =
      qPochhammer q q (∑ i, a i) := by
  let P := qDysonPolynomial a (Polynomial.X : Polynomial ℂ)
  let U (k : ℕ) : Polynomial ℂ := ∏ t ∈ range k, (1 - Polynomial.X^(t + 1))
  let F : Polynomial ℂ := P.coeff (qDysonDegree a) * (∏ i, U (a i)) - U (∑ i, a i)
  have he (z : ℂ) : F.eval z =
        (qDysonLaurent n a z).coeff 0 * (∏ i, qPochhammer z z (a i)) -
          qPochhammer z z (∑ i, a i) := by
    have hmap : MvPolynomial.map (Polynomial.evalRingHom z) P = qDysonPolynomial a z := by
      simp only [P, qDysonPolynomial, map_prod, apply_ite (MvPolynomial.map _), map_mul,
        map_sub, MvPolynomial.map_X, MvPolynomial.map_C, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, map_one]
    have hcoeff : (Polynomial.evalRingHom z) (P.coeff (qDysonDegree a)) =
        (qDysonLaurent n a z).coeff 0 := by
      rw [← MvPolynomial.coeff_map, hmap, qDyson_coeff_eq_constantTerm]
    have hU (k : ℕ) : (Polynomial.evalRingHom z) (U k) = qPochhammer z z k := by
      rw [qPochhammer_eq_prod]
      simp only [U, map_prod, map_sub, map_one, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_X]
      refine prod_congr rfl fun t _ => ?_
      rw [pow_succ', mul_comm]
    change (Polynomial.evalRingHom z) F = _
    simp only [F, map_sub, map_mul, map_prod, hcoeff, hU]
  have hroots : Complex.ofReal '' Set.Ioo 0 1 ⊆ {z | F.IsRoot z} := by
    rintro z ⟨r, hr, rfl⟩
    have hq : Function.Injective (fun k : ℕ => (r : ℂ)^k) := by
      intro i j hij
      apply (pow_right_strictAnti₀ hr.1 hr.2).injective
      exact Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using hij)
    change F.eval (r : ℂ) = 0
    rw [he, qDyson_constantTerm_mul_of_pow_injective a (r : ℂ) hq, sub_self]
  have hF : F = 0 := F.eq_zero_of_infinite_isRoot
    (((Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image Complex.ofReal_injective.injOn).mono
      hroots)
  have hv := he q
  rw [hF, Polynomial.eval_zero] at hv
  exact sub_eq_zero.mp hv.symm

/-- The quotient form of the q-Dyson identity, with exactly the needed denominator condition. -/
@[dlmf 17.14.E1]
theorem qDyson_constantTerm (n : ℕ) (a : Fin n → ℕ) (q : ℂ)
    (hden : ∀ i, qPochhammer q q (a i) ≠ 0) :
    (qDysonLaurent n a q).coeff 0 =
      qPochhammer q q (∑ i, a i) / (∏ i, qPochhammer q q (a i)) := by
  exact (eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ => hden i)).mpr
    (qDyson_constantTerm_mul n a q)

end DLMF.QHypergeometric
