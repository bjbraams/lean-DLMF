/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries

import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Elementary.ElementaryValueTools
import DLMFMathlib.RingTheory.Binomial
import DLMFMathlib.RingTheory.PowerSeries.LagrangeBurmann
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Bailey's finite reciprocity and terminating evaluation

Andrews, Askey and Roy, *Special Functions*, Theorem 2.4.6 and equation (3.11.7).
All truncated sums use the existing canonical finite-sum definition. Their
regularity hypotheses concern only the retained terms.

## Main results

* `bailey_finite_sum_reciprocity`: Bailey's reciprocity between two finite initial hypergeometric
  sums
* `bailey_terminating_fourFThree`: Bailey's terminating half-parameter ₄F₃ evaluation
* `bailey_pochhammer_ratio_recurrence`: The second-order Pfaff recurrence for the rational value in
  Bailey's evaluation
* `vandermonde_pochhammer_ratio_recurrence`: Pfaff's first-order recurrence for the terminating
  Vandermonde quotient
-/

public noncomputable section

open Finset Complex Filter PowerSeries
open scoped Classical Nat Topology

namespace DLMF.Hypergeometric

/-- Normalized summand for Bailey’s finite reciprocity identity. -/
private def baileyNormalizedTerm (x y u : ℂ) (j m : ℕ) : ℂ :=
  pochhammer x (m + 1) * pochhammer y (m + 1) * pochhammer x j * pochhammer y j *
    pochhammer u (m + j) /
    ((m ! : ℂ) * j.factorial * pochhammer u m * pochhammer u j *
      pochhammer (x + y + 1) (m + j))

/-- Partial sum of the normalized Bailey terms. -/
private def baileyNormalizedSum (x y u : ℂ) (n m : ℕ) : ℂ :=
  ∑ j ∈ range (n + 1), baileyNormalizedTerm x y u j m

/-- The mixed difference factors into a product symmetric in the two cutoffs. -/
private theorem baileyNormalizedTerm_mixed (x y u : ℂ) (n m : ℕ)
    (hu : ∀ k : ℕ, u ≠ -k) (hw : ∀ k : ℕ, x + y + 1 ≠ -k) :
    baileyNormalizedTerm x y u (n + 1) (m + 1) - baileyNormalizedTerm x y u (n + 1) m =
      baileyNormalizedTerm x y u (m + 1) (n + 1) - baileyNormalizedTerm x y u (m + 1) n := by
  let w := x + y + 1
  let P (j k : ℕ) := pochhammer x (j + 1) * pochhammer y (j + 1) *
    pochhammer x (k + 1) * pochhammer y (k + 1) * pochhammer u (j + k + 1) /
    (((j + 1)! : ℂ) * ((k + 1)! : ℂ) * pochhammer u (j + 1) * pochhammer u (k + 1) *
      pochhammer w (j + k + 2))
  have hsym (j k : ℕ) : P j k = P k j := by
    simp only [P, Nat.add_comm j k]
    ring
  have hA (j k : ℕ) :
      baileyNormalizedTerm x y u (j + 1) (k + 1) =
        P j k * ((x + (k + 1 : ℕ)) * (y + (k + 1 : ℕ)) * (u + (j + k + 1 : ℕ))) := by
    simp only [baileyNormalizedTerm, P, show k + 1 + (j + 1) = j + k + 2 by omega,
      pochhammer_succ x (k + 1), pochhammer_succ y (k + 1),
      show j + k + 2 = (j + k + 1) + 1 from rfl, pochhammer_succ u (j + k + 1)]
    ring
  have hB (j k : ℕ) :
      baileyNormalizedTerm x y u (j + 1) k =
        P j k * ((k + 1 : ℕ) * (u + k) * (w + (j + k + 1 : ℕ))) := by
    simp only [baileyNormalizedTerm, P, show k + (j + 1) = j + k + 1 by omega,
      Nat.factorial_succ k, Nat.cast_mul, pochhammer_succ u k,
      show j + k + 2 = (j + k + 1) + 1 from rfl, pochhammer_succ w (j + k + 1)]
    change pochhammer x (k + 1) * pochhammer y (k + 1) * pochhammer x (j + 1) *
      pochhammer y (j + 1) * pochhammer u (j + k + 1) /
        ((k ! : ℂ) * ((j + 1)! : ℂ) * pochhammer u k * pochhammer u (j + 1) *
          pochhammer w (j + k + 1)) = _
    have hu₀ := pochhammer_ne_zero_of_not_neg_nat hu k
    have hu₁ := pochhammer_ne_zero_of_not_neg_nat hu (j + 1)
    have hu₂ := pochhammer_ne_zero_of_not_neg_nat hu (k + 1)
    have hw₁ := pochhammer_ne_zero_of_not_neg_nat hw (j + k + 1)
    have hw₂ := pochhammer_ne_zero_of_not_neg_nat hw (j + k + 2)
    change pochhammer w (j + k + 1) ≠ 0 at hw₁
    rw [pochhammer_succ] at hu₂ hw₂
    change pochhammer w (j + k + 1) * (w + (j + k + 1 : ℕ)) ≠ 0 at hw₂
    have hj : (((j + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
    have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk' : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw' := right_ne_zero_of_mul hw₂
    generalize w + (j + k + 1 : ℕ) = A at *
    field_simp [hu₀, hu₁, hw₁, hj, hk, hk', right_ne_zero_of_mul hu₂, hw']
  rw [hA n m, hB n m, hA m n, hB m n, hsym m n]
  push_cast
  dsimp only [w]
  ring

/-- Boundary factor for Bailey’s telescoping identity. -/
private def baileyNormalizedEdge (x y : ℂ) (j : ℕ) : ℂ :=
  pochhammer x (j + 1) * pochhammer y (j + 1) /
    ((j ! : ℂ) * pochhammer (x + y + 1) j)

/-- Evaluate the normalized sum at index zero. -/
private theorem baileyNormalizedSum_zero (x y u : ℂ) (m : ℕ)
    (hu : ∀ k : ℕ, u ≠ -k) :
    baileyNormalizedSum x y u 0 m = baileyNormalizedEdge x y m := by
  simp only [baileyNormalizedSum, zero_add, sum_range_one, baileyNormalizedTerm,
    baileyNormalizedEdge, pochhammer_zero, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  field_simp [pochhammer_ne_zero_of_not_neg_nat hu m]

/-- Successive boundary differences for the normalized terms. -/
private theorem baileyNormalizedEdge_step (x y u : ℂ) (j : ℕ)
    (hu : ∀ k : ℕ, u ≠ -k) (hw : ∀ k : ℕ, x + y + 1 ≠ -k) :
    baileyNormalizedEdge x y (j + 1) - baileyNormalizedEdge x y j =
      baileyNormalizedTerm x y u (j + 1) 0 := by
  let w := x + y + 1
  have hW := pochhammer_ne_zero_of_not_neg_nat hw j
  have hW' := pochhammer_ne_zero_of_not_neg_nat hw (j + 1)
  have hU := pochhammer_ne_zero_of_not_neg_nat hu (j + 1)
  rw [pochhammer_succ] at hW'
  have hj : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hj' : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [baileyNormalizedEdge, baileyNormalizedTerm, pochhammer_one, pochhammer_zero,
    Nat.zero_add, Nat.factorial_zero, Nat.cast_one, Nat.factorial_succ j, Nat.cast_mul,
    pochhammer_succ x (j + 1), pochhammer_succ y (j + 1), pochhammer_succ (x + y + 1) j, one_mul]
  field_simp [hj, hj', hW, hU, right_ne_zero_of_mul hW']
  push_cast
  ring

/-- The boundary values and the mixed differences determine the rectangular array. -/
private theorem baileyNormalizedSum_symm (x y u : ℂ) (n m : ℕ)
    (hu : ∀ k : ℕ, u ≠ -k) (hw : ∀ k : ℕ, x + y + 1 ≠ -k) :
    baileyNormalizedSum x y u n m = baileyNormalizedSum x y u m n := by
  let S := baileyNormalizedSum x y u
  let T := baileyNormalizedTerm x y u
  have hStep (j k : ℕ) : S (j + 1) k = S j k + T (j + 1) k := by
    simp only [S, T, baileyNormalizedSum, sum_range_succ _ (j + 1)]
  have he (j : ℕ) : S j 0 = baileyNormalizedEdge x y j := by
    induction j with
    | zero => exact baileyNormalizedSum_zero x y u 0 hu
    | succ j ih =>
      rw [hStep, ih]
      change baileyNormalizedEdge x y j + baileyNormalizedTerm x y u (j + 1) 0 = _
      rw [← baileyNormalizedEdge_step x y u j hu hw]
      ring
  have hb (j : ℕ) : S 0 j = S j 0 :=
    (baileyNormalizedSum_zero x y u j hu).trans (he j).symm
  change S n m = S m n
  induction n generalizing m with
  | zero => exact hb m
  | succ n ih =>
    induction m with
    | zero => exact (hb (n + 1)).symm
    | succ m hm =>
      calc
        S (n + 1) (m + 1) = S n (m + 1) + T (n + 1) (m + 1) := hStep n (m + 1)
        _ = S (m + 1) n + T (n + 1) (m + 1) := by rw [ih (m + 1)]
        _ = S m n + T (m + 1) n + T (n + 1) (m + 1) := by rw [hStep m n]
        _ = S n m + T (n + 1) m + T (m + 1) (n + 1) := by
          rw [← ih m]
          dsimp only [T]
          linear_combination baileyNormalizedTerm_mixed x y u n m hu hw
        _ = S (m + 1) (n + 1) := by rw [← hStep n m, hm, ← hStep m (n + 1)]


/-- Gamma quotient form of Bailey’s finite sum. -/
private def baileyGammaSum (x y u : ℂ) (n m : ℕ) : ℂ :=
  Gamma (x + (m + 1 : ℕ)) * Gamma (y + (m + 1 : ℕ)) /
      (Gamma (↑(m + 1 : ℕ)) * Gamma (x + y + (m + 1 : ℕ))) *
    generalizedHypergeometricTruncated n {x, y, u + m} {u, x + y + (m + 1 : ℕ)} 1

/-- Extract the gamma factors from the normalized sum. -/
private theorem baileyGammaSum_factor (x y u : ℂ) (n m : ℕ)
    (hx : ∀ k : ℕ, x ≠ -k) (hy : ∀ k : ℕ, y ≠ -k)
    (hu : ∀ k : ℕ, u ≠ -k) (hw : ∀ k : ℕ, x + y + 1 ≠ -k) :
    baileyGammaSum x y u n m =
      (Gamma x * Gamma y / Gamma (x + y + 1)) * baileyNormalizedSum x y u n m := by
  let w := x + y + 1
  have hwM : ∀ k : ℕ, w + m ≠ -k := by
    intro k h
    apply hw (k + m)
    push_cast
    linear_combination h
  have hGamma (z : ℂ) (hz : ∀ k : ℕ, z ≠ -k) (j : ℕ) :
      Gamma (z + j) = pochhammer z j * Gamma z :=
    (div_eq_iff (Gamma_ne_zero hz)).mp (Gamma_add_nat_div_Gamma_eq z hz)
  have hwm : x + y + (m + 1 : ℕ) = w + m := by push_cast; dsimp [w]; ring
  simp only [baileyGammaSum, hwm, baileyNormalizedSum, generalizedHypergeometricTruncated,
    one_pow, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    baileyNormalizedTerm]
  change Gamma (x + (m + 1 : ℕ)) * Gamma (y + (m + 1 : ℕ)) /
    (Gamma (↑(m + 1 : ℕ)) * Gamma (w + m)) * _ =
      Gamma x * Gamma y / Gamma w * _
  have hden : Gamma (w + m) * pochhammer (w + m) j = Gamma w * pochhammer w (m + j) := by
    rw [mul_comm (Gamma (w + m)), ← hGamma _ hwM j, add_assoc, ← Nat.cast_add, hGamma _ hw (m + j)]
    ring
  have hnum : pochhammer (u + m) j = pochhammer u (m + j) / pochhammer u m :=
    (eq_div_iff (pochhammer_ne_zero_of_not_neg_nat hu m)).2 (by
      rw [pochhammer_add, mul_comm])
  rw [hGamma _ hx (m + 1), hGamma _ hy (m + 1), Nat.cast_add, Nat.cast_one,
    Gamma_nat_eq_factorial, hnum]
  rw [div_mul_div_comm, div_mul_div_comm]
  simp only [← mul_div_assoc, div_div]
  congr 1
  · ring
  · calc
      _ = ((m ! : ℂ) * j.factorial * pochhammer u m * pochhammer u j) *
          (Gamma (w + m) * pochhammer (w + m) j) := by ring
      _ = _ := by rw [hden]; change _ = Gamma w * (_ * pochhammer w (m + j)); ring

/-- Eventual regularity of Bailey parameters. -/
private theorem bailey_eventually_regular (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, ∀ j : ℕ, w ≠ -(j : ℂ) := by
  by_cases hz : ∀ j : ℕ, z ≠ -(j : ℂ)
  · exact nhdsWithin_le_nhds (isOpen_not_neg_nat.mem_nhds hz)
  · push Not at hz
    obtain ⟨j, rfl⟩ := hz
    exact eventually_nhdsWithin_ne_neg_nat j

/-- Eventual regularity after affine parameter substitution. -/
private theorem bailey_eventually_regular_affine (z a : ℂ) (ha : a ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j : ℕ, z + a * t ≠ -(j : ℂ) := by
  have ht : Tendsto (fun t : ℂ => z + a * t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] z) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun t : ℂ => z + a * t) 0 := by fun_prop
      simpa only [mul_zero, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      intro he
      exact mul_ne_zero ha ht (by linear_combination he)
  exact ht.eventually (bailey_eventually_regular z)

/-- Continuous dependence of the rising factorial on Bailey parameters. -/
private theorem continuous_pochhammer_left (j : ℕ) :
    Continuous (fun z : ℂ => pochhammer z j) :=
  (ascPochhammer ℂ j).continuous

/-- Continuity of Bailey’s gamma sum away from poles. -/
private theorem continuous_baileyGammaSum (x y u : ℂ) (n m : ℕ)
    (hu : ∀ k ≤ n, pochhammer u k ≠ 0)
    (hc : ∀ k ≤ n, pochhammer (x + y + (m + 1 : ℕ)) k ≠ 0)
    (hx : ∀ k : ℕ, x + (m + 1 : ℕ) ≠ -k)
    (hy : ∀ k : ℕ, y + (m + 1 : ℕ) ≠ -k)
    (hw : ∀ k : ℕ, x + y + (m + 1 : ℕ) ≠ -k) :
    ContinuousAt (fun t : ℂ => baileyGammaSum (x + t) (y + t) (u + t) n m) 0 := by
  let X : ℂ → ℂ := fun t => x + t
  let Y : ℂ → ℂ := fun t => y + t
  let U : ℂ → ℂ := fun t => u + t
  let W : ℂ → ℂ := fun t => X t + Y t + ((m + 1 : ℕ) : ℂ)
  have CX : ContinuousAt X 0 := continuousAt_const.add continuousAt_id
  have CY : ContinuousAt Y 0 := continuousAt_const.add continuousAt_id
  have CU : ContinuousAt U 0 := continuousAt_const.add continuousAt_id
  have CW : ContinuousAt W 0 := (CX.add CY).add_const _
  have hx₀ : ∀ k : ℕ, X 0 + (m + 1 : ℕ) ≠ -k := by simpa only [X, add_zero] using hx
  have hy₀ : ∀ k : ℕ, Y 0 + (m + 1 : ℕ) ≠ -k := by simpa only [Y, add_zero] using hy
  have hw₀ : ∀ k : ℕ, W 0 ≠ -k := by simpa only [W, X, Y, add_zero] using hw
  have hcX : ContinuousAt (fun t => Gamma (X t + (m + 1 : ℕ))) 0 :=
    (continuousAt_Gamma _ hx₀).comp (x := (0 : ℂ))
      (f := fun t => X t + (m + 1 : ℕ)) (CX.add_const _)
  have hcY : ContinuousAt (fun t => Gamma (Y t + (m + 1 : ℕ))) 0 :=
    (continuousAt_Gamma _ hy₀).comp (x := (0 : ℂ))
      (f := fun t => Y t + (m + 1 : ℕ)) (CY.add_const _)
  have hcW : ContinuousAt (fun t => Gamma (W t)) 0 := (continuousAt_Gamma _ hw₀).comp CW
  have hg : Gamma (↑(m + 1 : ℕ)) * Gamma (W 0) ≠ 0 := by
    rw [Nat.cast_succ, Gamma_nat_eq_factorial]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero) (Gamma_ne_zero hw₀)
  have hfrac : ContinuousAt
      (fun t => Gamma (X t + (m + 1 : ℕ)) * Gamma (Y t + (m + 1 : ℕ)) /
        (Gamma (↑(m + 1 : ℕ)) * Gamma (W t))) 0 :=
    (hcX.mul hcY).div (continuousAt_const.mul hcW) hg
  have htrunc : ContinuousAt (fun t => generalizedHypergeometricTruncated n
      {X t, Y t, U t + m} {U t, W t} 1) 0 := by
    simp only [generalizedHypergeometricTruncated, one_pow, mul_one]
    refine tendsto_finsetSum _ fun j hj => ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hden : pochhammer (U 0) j * pochhammer (W 0) j * (j ! : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero
        (by simpa only [U, add_zero] using hu j hjn)
        (by simpa only [W, X, Y, add_zero] using hc j hjn))
        (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
    have hpoch (f : ℂ → ℂ) (hf : ContinuousAt f 0) :
        ContinuousAt (fun t => pochhammer (f t) j) 0 :=
      (continuous_pochhammer_left j).continuousAt.comp (x := (0 : ℂ)) (f := f) hf
    have HN : ContinuousAt (fun t => pochhammer (X t) j *
        (pochhammer (Y t) j * pochhammer (U t + m) j)) 0 :=
      (hpoch X CX).mul ((hpoch Y CY).mul (hpoch _ (CU.add_const _)))
    have HD : ContinuousAt (fun t => pochhammer (U t) j * pochhammer (W t) j * (j ! : ℂ)) 0 :=
      ((hpoch U CU).mul (hpoch W CW)).mul_const _
    simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    exact (HN.div HD hden).tendsto
  exact hfrac.mul htrunc

/-- Bailey's reciprocity between two finite initial hypergeometric sums.
Andrews–Askey–Roy, *Special Functions*, Theorem 2.4.6, pp. 92–94. -/
theorem bailey_finite_sum_reciprocity {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x y u : ℂ)
    (hu : ∀ k ≤ max m n, pochhammer u k ≠ 0)
    (hcm : ∀ k < n, pochhammer (x + y + m) k ≠ 0)
    (hcn : ∀ k < m, pochhammer (x + y + n) k ≠ 0)
    (hgamma : ∀ z ∈ ({x + m, y + m, x + y + m,
      x + n, y + n, x + y + n} : Finset ℂ), ∀ k : ℕ, z ≠ -(k : ℂ)) :
    Complex.Gamma (x + m) * Complex.Gamma (y + m) /
        (Complex.Gamma m * Complex.Gamma (x + y + m)) *
      generalizedHypergeometricTruncated (n - 1)
        {x, y, u + m - 1} {u, x + y + m} 1 =
      Complex.Gamma (x + n) * Complex.Gamma (y + n) /
        (Complex.Gamma n * Complex.Gamma (x + y + n)) *
      generalizedHypergeometricTruncated (m - 1)
        {x, y, u + n - 1} {u, x + y + n} 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have huM (k : ℕ) (hk : k ≤ M) : pochhammer u k ≠ 0 :=
    hu k (le_max_of_le_left (by omega))
  have huN (k : ℕ) (hk : k ≤ N) : pochhammer u k ≠ 0 :=
    hu k (le_max_of_le_right (by omega))
  have hL : ContinuousAt (fun t : ℂ => baileyGammaSum (x + t) (y + t) (u + t) N M) 0 :=
    continuous_baileyGammaSum x y u N M huN (fun k hk => hcm k (by omega))
      (hgamma _ (by simp)) (hgamma _ (by simp)) (hgamma _ (by simp))
  have hR : ContinuousAt (fun t : ℂ => baileyGammaSum (x + t) (y + t) (u + t) M N) 0 :=
    continuous_baileyGammaSum x y u M N huM (fun k hk => hcn k (by omega))
      (hgamma _ (by simp)) (hgamma _ (by simp)) (hgamma _ (by simp))
  have heq : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ),
      baileyGammaSum (x + t) (y + t) (u + t) N M =
        baileyGammaSum (x + t) (y + t) (u + t) M N := by
    filter_upwards [bailey_eventually_regular_affine x 1 one_ne_zero,
      bailey_eventually_regular_affine y 1 one_ne_zero,
      bailey_eventually_regular_affine u 1 one_ne_zero,
      bailey_eventually_regular_affine (x + y + 1) 2 (by norm_num)] with t hx hy hu hw
    simp only [one_mul] at hx hy hu
    rw [show x + y + 1 + 2 * t = (x + t) + (y + t) + 1 by ring] at hw
    rw [baileyGammaSum_factor _ _ _ _ _ hx hy hu hw,
      baileyGammaSum_factor _ _ _ _ _ hx hy hu hw,
      baileyNormalizedSum_symm _ _ _ N M hu hw]
  have h := tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.symm))
  simp only [add_zero] at h
  simp only [Nat.succ_sub_one,
    show u + (M.succ : ℕ) - 1 = u + M by push_cast; ring,
    show u + (N.succ : ℕ) - 1 = u + N by push_cast; ring]
  exact h


/-- Formal binomial series for (1 − X) raised to a complex power. -/
private def baileyBinomial (a : ℂ) : ℂ⟦X⟧ :=
  rescale (-1) (PowerSeries.binomialSeries ℂ a)

/-- Adding exponents multiplies the binomial series. -/
private theorem baileyBinomial_add (a b : ℂ) :
    baileyBinomial (a + b) = baileyBinomial a * baileyBinomial b := by
  simp only [baileyBinomial, binomialSeries_add, map_mul]

/-- Binomial series for a natural exponent. -/
private theorem baileyBinomial_nat (n : ℕ) :
    baileyBinomial n = (1 - X) ^ n := by
  simp only [baileyBinomial, binomialSeries_nat, map_pow, map_add, map_one, rescale_neg_one_X,
    ← sub_eq_add_neg]

/-- Coefficient formula for the reflected binomial series. -/
private theorem baileyBinomial_coeff (a : ℂ) (n : ℕ) :
    coeff n (baileyBinomial a) = pochhammer (-a) n / n ! := by
  simp only [baileyBinomial, coeff_rescale, binomialSeries_coeff, smul_eq_mul, mul_one]
  rw [← neg_neg a, Ring.choose_neg_eq_ascPochhammer_div, neg_neg]
  calc
    _ = ((-1 : ℂ) * -1) ^ n * pochhammer (-a) n / n ! := by rw [mul_pow]; ring
    _ = _ := by norm_num

/-- Natural powers of the binomial series. -/
private theorem baileyBinomial_pow (a : ℂ) (n : ℕ) :
    baileyBinomial a ^ n = baileyBinomial (a * n) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.cast_zero, mul_zero] using (baileyBinomial_nat 0).symm
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, baileyBinomial_add]

/-- Quadratic substitution X divided by (1 − X)². -/
private def baileyQuadraticCoordinate : ℂ⟦X⟧ :=
  X * ((1 - X) ^ 2 : ℂ⟦X⟧)⁻¹

/-- The quadratic substitution has zero constant coefficient. -/
private theorem baileyQuadraticCoordinate_constant :
    constantCoeff baileyQuadraticCoordinate = 0 := by
  simp [baileyQuadraticCoordinate]

/-- The linear coefficient of the quadratic substitution is a unit. -/
private theorem baileyQuadraticCoordinate_unit :
    IsUnit (coeff 1 baileyQuadraticCoordinate) := by
  change IsUnit (coeff (0 + 1) (X * ((1 - X) ^ 2 : ℂ⟦X⟧)⁻¹))
  simp [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]

/-- Compositional inverse of Bailey’s quadratic substitution. -/
private def baileyQuadraticInverse : ℂ⟦X⟧ :=
  baileyQuadraticCoordinate.substInvOfIsUnit baileyQuadraticCoordinate_unit

/-- Inverse square factor as a binomial series. -/
private theorem baileyBinomial_invSquare :
    ((1 - X) ^ 2 : ℂ⟦X⟧)⁻¹ = baileyBinomial (-2) := by
  have hB := baileyBinomial_add (-2) 2
  rw [neg_add_cancel, ← Nat.cast_two, baileyBinomial_nat, ← Nat.cast_zero, baileyBinomial_nat,
    pow_zero] at hB
  apply (inv_eq_iff_mul_eq_one (by simp : constantCoeff ((1 - X) ^ 2 : ℂ⟦X⟧) ≠ 0)).2
  simpa only [Nat.cast_two, mul_comm] using hB.symm

/-- Jacobian factor for the quadratic substitution. -/
private theorem baileyBinomial_jacobian (a : ℂ) :
    baileyBinomial a *
      (1 - X * derivative (((1 - X) ^ 2) : ℂ⟦X⟧) * ((1 - X) ^ 2 : ℂ⟦X⟧)⁻¹) =
      baileyBinomial (a - 1) * (1 + X) := by
  rw [derivative_pow]
  simp only [map_sub, derivative_one, derivative_X, zero_sub, pow_one, Nat.reduceSubDiff]
  have h := baileyBinomial_add (a - 1) 1
  rw [sub_add_cancel, ← Nat.cast_one, baileyBinomial_nat, pow_one] at h
  rw [h]
  simp only [Nat.cast_one]
  have hC : ((1 - X) ^ 2 : ℂ⟦X⟧) * ((1 - X) ^ 2 : ℂ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  linear_combination (2 * X * baileyBinomial (a - 1)) * hC

-- The coordinate is X/(1-X)². Its logarithmic Jacobian multiplies the binomial
-- series by (1+X)/(1-X), so Bürmann extraction stays within binomial series.
/-- Intermediate coefficient identity for Lagrange inversion. -/
private theorem coeff_baileyBinomial_subst_baileyQuadraticInverse (a : ℂ) (n : ℕ) :
    coeff n ((baileyBinomial a).subst baileyQuadraticInverse) =
      coeff n (baileyBinomial (a + 2 * n - 1) * (1 + X)) := by
  have hT : constantCoeff baileyQuadraticInverse = 0 :=
    constantCoeff_substInvOfIsUnit _ _
  have hTH : baileyQuadraticInverse.subst baileyQuadraticCoordinate = X :=
    subst_substInvOfIsUnit_left _ baileyQuadraticCoordinate_constant _
  have hExtract := coeff_subst_inverse_coordinate
    (by simp : constantCoeff ((1 - X) ^ 2 : ℂ⟦X⟧) ≠ 0) hT hTH
    (baileyBinomial_jacobian a) n
  rw [hExtract, ← pow_mul, ← baileyBinomial_nat, mul_right_comm, ← baileyBinomial_add]
  push_cast
  ring_nf

/-- Coefficient formula after inverse quadratic substitution. -/
private theorem baileyBinomial_inverseCoeff (a : ℂ) (k : ℕ)
    (ha : pochhammer (a + 1) k ≠ 0) :
    coeff k ((baileyBinomial a).subst baileyQuadraticInverse) =
      (-1 : ℂ) ^ k * pochhammer a (2 * k) / (pochhammer (a + 1) k * k.factorial) := by
  rw [coeff_baileyBinomial_subst_baileyQuadraticInverse]
  cases k with
  | zero =>
    rw [mul_add, mul_one, mul_comm _ (X : ℂ⟦X⟧), map_add, coeff_zero_X_mul, add_zero,
      baileyBinomial_coeff]
    simp [pochhammer_zero]
  | succ k =>
    rw [mul_add, mul_one, mul_comm _ (X : ℂ⟦X⟧), map_add, coeff_succ_X_mul,
      baileyBinomial_coeff, baileyBinomial_coeff]
    rw [show -(a + 2 * (↑(k + 1) : ℂ) - 1) =
        1 - (a + (k + 1 : ℕ)) - (k + 1 : ℕ) by push_cast; ring,
      pochhammer_reflect (a + (k + 1 : ℕ)) (k + 1)]
    rw [show 1 - (a + (k + 1 : ℕ)) - (k + 1 : ℕ) =
        1 - (a + (k + 1 : ℕ) + 1) - k by push_cast; ring,
      pochhammer_reflect (a + (k + 1 : ℕ) + 1) k,
      pochhammer_succ_left (a + (k + 1 : ℕ)) k]
    rw [show 2 * (k + 1) = ((k + 1) + k) + 1 by omega, pochhammer_succ_left,
      pochhammer_add (a + 1) (k + 1) k,
      show a + 1 + (k + 1 : ℕ) = a + (k + 1 : ℕ) + 1 by ring,
      Nat.factorial_succ k, Nat.cast_mul, pow_succ (-1 : ℂ) k]
    have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk' : (↑(k + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [ha, hk, hk']
    push_cast
    ring

-- After substitution into the original coordinate, multiply by (1-X)^(-b)
-- and compare coefficients. Degree n only uses the first n+1 inverse coefficients.
/-- Finite sum for the coefficient after inverse substitution. -/
private theorem baileyBinomial_inverseCoeff_sum (a b : ℂ) (n : ℕ)
    (ha : ∀ k ≤ n, pochhammer (a + 1) k ≠ 0) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * pochhammer a (2 * k) /
        (pochhammer (a + 1) k * k.factorial) *
        (pochhammer (b + 2 * k) (n - k) / (n - k).factorial) =
      pochhammer (b - a) n / n ! := by
  let G : ℂ⟦X⟧ := (baileyBinomial a).subst baileyQuadraticInverse
  have hT : constantCoeff baileyQuadraticInverse = 0 :=
    constantCoeff_substInvOfIsUnit _ _
  have hTH : baileyQuadraticInverse.subst baileyQuadraticCoordinate = X :=
    subst_substInvOfIsUnit_left _ baileyQuadraticCoordinate_constant _
  have hG : G.subst baileyQuadraticCoordinate = baileyBinomial a := by
    dsimp [G]
    rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hT)
      (HasSubst.of_constantCoeff_zero' baileyQuadraticCoordinate_constant), hTH, X_subst]
  have H := coeff_mul_subst_eq_sum_range (baileyBinomial (-b)) _ G
    baileyQuadraticCoordinate_constant n
  rw [hG, ← baileyBinomial_add, baileyBinomial_coeff,
    show -(-b + a) = b - a by ring] at H
  rw [H]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show coeff k G = _ from baileyBinomial_inverseCoeff a k (ha k hkn),
    baileyQuadraticCoordinate, mul_pow, baileyBinomial_invSquare, baileyBinomial_pow,
    mul_left_comm, coeff_X_pow_mul', ite_eq_left hkn, ← baileyBinomial_add,
    baileyBinomial_coeff, show -(-b + -2 * k) = b + 2 * k by ring]

/-- Bailey's terminating half-parameter ₄F₃ evaluation.
Andrews–Askey–Roy, *Special Functions*, equation (3.11.7), also §3.12. -/
theorem bailey_terminating_fourFThree (a b : ℂ) (n : ℕ)
    (h₁ : ∀ k ≤ n, pochhammer (b / 2) k ≠ 0)
    (h₂ : ∀ k ≤ n, pochhammer ((b + 1) / 2) k ≠ 0)
    (h₃ : ∀ k ≤ n, pochhammer (a + 1) k ≠ 0)
    (hb : pochhammer b n ≠ 0) :
    generalizedHypergeometricTruncated n
      {a / 2, (a + 1) / 2, b + n, -(n : ℂ)} {b / 2, (b + 1) / 2, a + 1} 1 =
      pochhammer (b - a) n / pochhammer b n := by
  let f (k : ℕ) :=
    (-1 : ℂ) ^ k * pochhammer a (2 * k) / (pochhammer (a + 1) k * k.factorial) *
      (pochhammer (b + 2 * k) (n - k) / (n - k).factorial)
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  calc
    _ = (∑ k ∈ range (n + 1), f k) * ((n ! : ℂ) / pochhammer b n) := by
      rw [generalizedHypergeometricTruncated, Finset.sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      have hdup (z : ℂ) : pochhammer z (2 * k) =
          4 ^ k * (pochhammer (z / 2) k * pochhammer ((z + 1) / 2) k) := by
        simpa only [show 2 * (z / 2) = z by ring, show z / 2 + 1 / 2 = (z + 1) / 2 by ring,
          mul_assoc] using pochhammer_two_mul_two_mul (z / 2) k
      have hq : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have hB : pochhammer b (2 * k) ≠ 0 := by
        rw [hdup]
        exact mul_ne_zero hq (mul_ne_zero (h₁ k hkn) (h₂ k hkn))
      have hratio : pochhammer (a / 2) k * pochhammer ((a + 1) / 2) k /
          (pochhammer (b / 2) k * pochhammer ((b + 1) / 2) k) =
            pochhammer a (2 * k) / pochhammer b (2 * k) := by
        rw [hdup a, hdup b]
        exact (mul_div_mul_left _ _ hq).symm
      have hshift : pochhammer (b + n) k / pochhammer b (2 * k) =
          pochhammer (b + 2 * k) (n - k) / pochhammer b n := by
        apply (div_eq_div_iff hB hb).2
        rw [mul_comm _ (pochhammer b n), ← pochhammer_add,
          mul_comm _ (pochhammer b (2 * k)),
          show b + 2 * (k : ℂ) = b + (2 * k : ℕ) by push_cast; ring,
          ← pochhammer_add, show 2 * k + (n - k) = n + k by omega]
      have hnf : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
      have hdesc : (n.descFactorial k : ℂ) = (n ! : ℂ) / (n - k)! := by
        apply (eq_div_iff hnf).2
        rw [mul_comm, ← Nat.cast_mul, Nat.factorial_mul_descFactorial hkn]
      simp only [one_pow, mul_one, generalizedHypergeometricCoeff, pochhammerProduct,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, f]
      calc
        _ = (pochhammer (a / 2) k * pochhammer ((a + 1) / 2) k /
              (pochhammer (b / 2) k * pochhammer ((b + 1) / 2) k)) *
            (pochhammer b (2 * k) * (pochhammer (b + n) k / pochhammer b (2 * k))) *
            (pochhammer (-↑n) k / (pochhammer (a + 1) k * k.factorial)) := by
          rw [mul_div_cancel₀ _ hB]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ = _ := by
          rw [hratio, hshift, pochhammer_neg_coe_nat, hdesc]
          field_simp [hB, hb, h₃ k hkn, hnf, Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    _ = _ := by
      rw [show (∑ k ∈ range (n + 1), f k) = _ from baileyBinomial_inverseCoeff_sum a b n h₃]
      field_simp [hn, hb]


/-- The second-order Pfaff recurrence for the rational value in Bailey's evaluation.
Andrews–Askey–Roy, *Special Functions*, §§3.11–3.12. -/
theorem bailey_pochhammer_ratio_recurrence (a b : ℂ) (n : ℕ)
    (hb : ∀ k ≤ n + 2, pochhammer b k ≠ 0) :
    (n + 1 : ℂ) * (a - b - n) * (pochhammer (b - a) n / pochhammer b n) +
      (-a ^ 2 + a * b - a + 2 * n * b + 3 * b + 2 + 4 * n + 2 * (n : ℂ) ^ 2) *
        (pochhammer (b - a) (n + 1) / pochhammer b (n + 1)) -
      (b + n + 1) * (a + n + 2) *
        (pochhammer (b - a) (n + 2) / pochhammer b (n + 2)) = 0 := by
  have hbn := hb n (by omega)
  have hbn₁ := hb (n + 1) (by omega)
  have hbn₂ := hb (n + 2) (by omega)
  rw [pochhammer_succ (b - a) (n + 1), pochhammer_succ b (n + 1),
    pochhammer_succ (b - a) n, pochhammer_succ b n]
  rw [pochhammer_succ b (n + 1)] at hbn₂
  rw [pochhammer_succ b n] at hbn₁
  push_cast at hbn₂ ⊢
  field_simp [right_ne_zero_of_mul hbn₁, right_ne_zero_of_mul hbn₂]
  ring

/-- Pfaff's first-order recurrence for the terminating Vandermonde quotient.
Andrews–Askey–Roy, *Special Functions*, §3.12.
The shifted Vandermonde sum has parameters `a+1,b+1`, so its numerator is unchanged. -/
theorem vandermonde_pochhammer_ratio_recurrence (a b : ℂ) (n : ℕ)
    (hb : b ≠ 0) (hbn : pochhammer b n ≠ 0) (hbn' : b + n ≠ 0) :
    pochhammer (b - a) (n + 1) / pochhammer b (n + 1) -
      pochhammer (b - a) n / pochhammer b n =
      -(a / b) * pochhammer (b - a) n / pochhammer (b + 1) n := by
  have hshift : b * pochhammer (b + 1) n = pochhammer b n * (b + n) := by
    have h := congrArg (fun p : Polynomial ℂ => p.eval b)
      (ascPochhammer_succ_left ℂ n)
    simpa only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_one, ← pochhammer_succ] using h.symm
  have hs : pochhammer (b + 1) n ≠ 0 := by
    intro h
    rw [h, mul_zero] at hshift
    exact mul_ne_zero hbn hbn' hshift.symm
  rw [pochhammer_succ, pochhammer_succ]
  field_simp
  linear_combination -a * pochhammer (b - a) n * hshift

end DLMF.Hypergeometric
