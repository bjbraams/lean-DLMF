/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.UnitArgumentDougall
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Identities.Whipple
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite well-poised generalized hypergeometric sums

The finite coefficient convention cancels the central factor before evaluating.
The finite Dougall and Whipple formulas therefore extend by continuity to all
parameters where the retained denominator factors are regular.
-/

public noncomputable section

open Finset Filter Complex Set
open scoped Topology

namespace DLMF.Hypergeometric

namespace VeryWellPoised

/-- The canceled very-well-poised coefficient, including its removable value at `a = 0`.
Andrews–Askey–Roy, *Special Functions*, §3.4, pp. 143–144. Upper parameters other than `a,a/2+1`
form `b`. -/
@[expose]
def coefficient (a : ℂ) (b : Multiset ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 1 else
    (a + 2 * k) * pochhammer (a + 1) (k - 1) * pochhammerProduct b k /
      (pochhammerProduct (b.map fun u => 1 + a - u) k * k.factorial)

/-- The defining canceled coefficient formula. -/
theorem coefficient_def (a : ℂ) (b : Multiset ℂ) (k : ℕ) :
    coefficient a b k = if k = 0 then 1 else
      (a + 2 * k) * pochhammer (a + 1) (k - 1) * pochhammerProduct b k /
        (pochhammerProduct (b.map fun u => 1 + a - u) k * k.factorial) := rfl

/-- The constant coefficient is one for every parameter, including `a = 0`. -/
@[simp] theorem coefficient_zero (a : ℂ) (b : Multiset ℂ) : coefficient a b 0 = 1 := by
  simp [coefficient]

/-- Appending an upper parameter contributes its own rising-factorial ratio. -/
theorem coefficient_cons (a u : ℂ) (b : Multiset ℂ) (k : ℕ) :
    coefficient a (u ::ₘ b) k =
      coefficient a b k * (pochhammer u k / pochhammer (1 + a - u) k) := by
  cases k with
  | zero => simp only [coefficient_zero, pochhammer_zero, div_one, mul_one]
  | succ k =>
    simp only [coefficient_def, Nat.succ_ne_zero, ite_false, pochhammerProduct,
      Multiset.map_cons, Multiset.prod_cons, div_eq_mul_inv, mul_inv]
    ring

/-- Repeated upper parameters reduce the coefficient to one rising-factorial ratio. -/
theorem coefficient_replicate (a : ℂ) (ha : a ≠ 0) (m k : ℕ) :
    coefficient a (Multiset.replicate m a) k =
      (1 + 2 * (k : ℂ) / a) * pochhammer a k ^ (m + 1) / (k.factorial : ℂ) ^ (m + 1) := by
  cases k with
  | zero => simp [pochhammer_zero]
  | succ k =>
    simp only [coefficient_def, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
      Multiset.map_replicate, add_sub_cancel_right, pochhammerProduct, Multiset.prod_replicate,
      pochhammer_nat_one, pow_succ _ m, pochhammer_succ_left a k]
    field_simp [ha]

end VeryWellPoised

/-- The rising factorial of fixed degree is continuous in its initial argument. -/
private theorem continuous_pochhammer_wellPoised (k : ℕ) :
    Continuous (fun z : ℂ => pochhammer z k) := (ascPochhammer ℂ k).continuous

attribute [local fun_prop] continuous_pochhammer_wellPoised

/-- The two half-parameter rising factorials satisfy the well-poised linear factor identity. -/
private theorem pochhammer_half_relation (a : ℂ) (k : ℕ) :
    a * pochhammer (a / 2 + 1) k = (a + 2 * (k : ℂ)) * pochhammer (a / 2) k := by
  linear_combination 2 * pochhammer_succ_left_mul (a / 2) k

/-- The canceled coefficient agrees with the ordinary series when the central
denominator factor is nonzero. -/
theorem VeryWellPoised.coefficient_eq_generalizedHypergeometricCoeff
    {a : ℂ} {b : Multiset ℂ} {k : ℕ} (ha : pochhammer (a / 2) k ≠ 0) :
    VeryWellPoised.coefficient a b k =
      generalizedHypergeometricCoeff (a ::ₘ (a / 2 + 1) ::ₘ b)
        ((a / 2) ::ₘ (b.map fun u => 1 + a - u)) k := by
  cases k with
  | zero =>
    simp [generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero]
  | succ k =>
    rw [VeryWellPoised.coefficient, ite_eq_right k.succ_ne_zero, Nat.add_sub_cancel]
    simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.map_cons,
      Multiset.prod_cons]
    rw [pochhammer_succ_left a]
    have h := div_eq_iff ha |>.mpr (pochhammer_half_relation a (k + 1))
    rw [← h]
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-- The well-poised finite sum equals the corresponding truncated hypergeometric value. -/
private theorem wellPoised_sum_eq_truncated {a : ℂ} {b : Multiset ℂ} {m : ℕ}
    (ha : ∀ n : ℕ, a / 2 ≠ -(n : ℂ)) :
    ∑ k ∈ range (m + 1), VeryWellPoised.coefficient a b k =
      generalizedHypergeometricTruncated m (a ::ₘ (a / 2 + 1) ::ₘ b)
        ((a / 2) ::ₘ (b.map fun u => 1 + a - u)) 1 := by
  rw [generalizedHypergeometricTruncated]
  exact sum_congr rfl fun k _ => by
    rw [one_pow, mul_one]
    exact VeryWellPoised.coefficient_eq_generalizedHypergeometricCoeff
      (pochhammer_ne_zero_of_not_neg_nat ha k)

/-- A nonconstant affine perturbation avoids exceptional integral parameters locally off the
center. -/
private theorem eventually_regular_wellPoised_affine (x v : ℂ) (hv : v ≠ 0) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ n : ℕ, x + v * t ≠ -(n : ℂ) := by
  have h : Tendsto (fun t : ℂ => x + v * t) (𝓝[≠] 0) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun t : ℂ => x + v * t) 0 := by fun_prop
      simpa only [mul_zero, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      change x + v * t ≠ x
      exact fun he => mul_ne_zero hv ht (add_right_inj x |>.mp (by simpa using he))
  refine h.eventually (p := fun z => ∀ n : ℕ, z ≠ -(n : ℂ)) ?_
  by_cases hx : ∀ n : ℕ, x ≠ -(n : ℂ)
  · exact nhdsWithin_le_nhds (isOpen_not_neg_nat.mem_nhds hx)
  · push Not at hx
    obtain ⟨n, rfl⟩ := hx
    exact eventually_nhdsWithin_ne_neg_nat n

/-- The list of parameter values at a common argument. -/
private def evaluateParameters (b : Multiset (ℂ → ℂ)) (t : ℂ) : Multiset ℂ :=
  b.map fun f => f t

/-- Continuous parameter functions give a continuous product of rising factorials. -/
private theorem continuousAt_pochhammerProduct_evaluated
    {b : Multiset (ℂ → ℂ)} {x : ℂ} (hb : ∀ f ∈ b, ContinuousAt f x) (k : ℕ) :
    ContinuousAt (fun t => pochhammerProduct (evaluateParameters b t) k) x := by
  induction b using Multiset.induction_on with
  | empty => simpa [evaluateParameters, pochhammerProduct] using
      (continuousAt_const : ContinuousAt (fun _ : ℂ => (1 : ℂ)) x)
  | cons f b ih =>
    simp only [evaluateParameters, pochhammerProduct, Multiset.map_cons, Multiset.prod_cons]
    apply ContinuousAt.mul
    · exact (continuous_pochhammer_wellPoised k).continuousAt.comp (hb f (by simp))
    · exact ih fun g hg => hb g (by simp [hg])

/-- The finite well-poised sum varies continuously where the denominators are regular. -/
private theorem continuousAt_wellPoised_sum {a : ℂ → ℂ} {b : Multiset (ℂ → ℂ)}
    {x : ℂ} (ha : ContinuousAt a x) (hb : ∀ f ∈ b, ContinuousAt f x) (m : ℕ)
    (hden : ∀ k ≤ m, pochhammerProduct ((evaluateParameters b x).map
      fun u => 1 + a x - u) k ≠ 0) :
    ContinuousAt (fun t =>
      ∑ k ∈ range (m + 1), VeryWellPoised.coefficient (a t) (evaluateParameters b t) k) x := by
  refine tendsto_finsetSum _ fun k hk => ?_
  by_cases h : k = 0
  · simp [h]
  · simp only [VeryWellPoised.coefficient, ite_eq_right h]
    have he := continuousAt_pochhammerProduct_evaluated hb k
    have hd :
        ContinuousAt (fun t =>
          pochhammerProduct ((evaluateParameters b t).map fun u => 1 + a t - u) k) x := by
      have H : ContinuousAt (fun t =>
          pochhammerProduct (evaluateParameters (b.map fun f t => 1 + a t - f t) t) k) x := by
        apply continuousAt_pochhammerProduct_evaluated
        intro f hf
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hf
        exact (continuousAt_const.add ha).sub (hb g hg)
      simpa only [evaluateParameters, Multiset.map_map, Function.comp_apply] using H
    have hne := mul_ne_zero (hden k (Nat.le_of_lt_succ (mem_range.mp hk)))
      (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    exact ((ha.add continuousAt_const).mul
      ((continuous_pochhammer_wellPoised (k - 1)).continuousAt.comp
        (ha.add continuousAt_const)) |>.mul he).div (hd.mul continuousAt_const) hne

/-- The truncated hypergeometric value is continuous at regular parameter data. -/
private theorem continuousAt_truncated_evaluated {a b : Multiset (ℂ → ℂ)} {x : ℂ}
    (ha : ∀ f ∈ a, ContinuousAt f x) (hb : ∀ f ∈ b, ContinuousAt f x)
    {m : ℕ} (hden : ∀ k ≤ m, pochhammerProduct (evaluateParameters b x) k ≠ 0) :
    ContinuousAt (fun t =>
      generalizedHypergeometricTruncated m (evaluateParameters a t)
        (evaluateParameters b t) 1) x := by
  simp only [generalizedHypergeometricTruncated, one_pow, mul_one]
  refine tendsto_finsetSum _ fun k hk => ?_
  unfold generalizedHypergeometricCoeff
  exact (continuousAt_pochhammerProduct_evaluated ha k).div
    ((continuousAt_pochhammerProduct_evaluated hb k).mul continuousAt_const)
    (mul_ne_zero (hden k (Nat.le_of_lt_succ (mem_range.mp hk)))
      (Nat.cast_ne_zero.mpr k.factorial_ne_zero))

/-- Nonvanishing of each rising factorial gives a nonzero product. -/
private theorem pochhammerProduct_ne_zero_of_each {b : Multiset ℂ} {m : ℕ}
    (h : ∀ u ∈ b, ∀ k ≤ m, pochhammer u k ≠ 0) :
    ∀ k ≤ m, pochhammerProduct b k ≠ 0 := by
  intro k hk
  unfold pochhammerProduct
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨u, hu, he⟩ := Multiset.mem_map.mp hz
  exact h u hu k hk he

/-- A nonzero product forces each constituent rising factorial to be nonzero. -/
private theorem pochhammer_ne_zero_of_mem_product {b : Multiset ℂ} {k : ℕ}
    (h : pochhammerProduct b k ≠ 0) {z : ℂ} (hz : z ∈ b) :
    pochhammer z k ≠ 0 := by
  intro he
  apply h
  unfold pochhammerProduct
  exact Multiset.prod_eq_zero (s := b.map fun x => pochhammer x k)
    (he ▸ Multiset.mem_map_of_mem (fun x => pochhammer x k) hz)

/-- Continuous functions agreeing in a punctured neighborhood agree at the center. -/
private theorem eq_of_punctured_eventuallyEq {f g : ℂ → ℂ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (he : f =ᶠ[𝓝[≠] 0] g) :
    f 0 = g 0 := tendsto_nhds_unique
  (hf.tendsto.mono_left nhdsWithin_le_nhds)
  ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)


/-- The terminating very-well-poised five-over-four summation with canceled parameters.
Andrews–Askey–Roy, *Special Functions*, Corollary 3.4.3, p. 144. -/
theorem sum_veryWellPoised_fiveFFour (a c d : ℂ) (m : ℕ)
    (hregular : ∀ u ∈ ({1 + a - c, 1 + a - d, 1 + a + m} : Multiset ℂ),
      ∀ k ≤ m, pochhammer u k ≠ 0) :
    ∑ k ∈ range (m + 1), VeryWellPoised.coefficient a {c, d, -(m : ℂ)} k =
      pochhammer (1 + a) m * pochhammer (1 + a - c - d) m /
        (pochhammer (1 + a - c) m * pochhammer (1 + a - d) m) := by
  let L (t : ℂ) := ∑ k ∈ range (m + 1), VeryWellPoised.coefficient (a + t) {c, d, -(m : ℂ)} k
  let R (t : ℂ) := pochhammer (1 + (a + t)) m * pochhammer (1 + (a + t) - c - d) m /
      (pochhammer (1 + (a + t) - c) m * pochhammer (1 + (a + t) - d) m)
  have hc : pochhammer (1 + a - c) m ≠ 0 := hregular _ (by simp) m le_rfl
  have hd : pochhammer (1 + a - d) m ≠ 0 := hregular _ (by simp) m le_rfl
  have hL : ContinuousAt L 0 := by
    refine continuousAt_wellPoised_sum (a := fun t => a + t)
      (b := {fun _ => c, fun _ => d, fun _ => -(m : ℂ)}) (by fun_prop) ?_ m ?_
    · intro f hf
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> exact continuousAt_const
    · simpa only [evaluateParameters, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, add_zero, sub_neg_eq_add] using
        pochhammerProduct_ne_zero_of_each hregular
  have hR : ContinuousAt R 0 := by
    dsimp only [R]
    fun_prop (disch := simpa only [add_zero] using mul_ne_zero hc hd)
  have he : L =ᶠ[𝓝[≠] 0] R := by
    filter_upwards [
      eventually_regular_wellPoised_affine (a / 2) (1 / 2) (by norm_num),
      eventually_regular_wellPoised_affine (1 + a - c) 1 one_ne_zero,
      eventually_regular_wellPoised_affine (1 + a - d) 1 one_ne_zero,
      eventually_regular_wellPoised_affine (1 + a + m) 1 one_ne_zero] with t h₀ hc hd hm
    have h₀' : ∀ n : ℕ, (a + t) / 2 ≠ -(n : ℂ) := by
      convert h₀ using 2; ring
    have hb : LowerParametersRegular
        {(a + t) / 2, a + t - c + 1, a + t - d + 1, a + t + m + 1} := by
      intro u hu
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact h₀'
      · convert hc using 2; ring
      · convert hd using 2; ring
      · convert hm using 2; ring
    have h := (wellPoised_sum_eq_truncated (b := {c, d, -(m : ℂ)}) (m := m) h₀').trans
      (by
        simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          show 1 + (a + t) - c = a + t - c + 1 by ring,
          show 1 + (a + t) - d = a + t - d + 1 by ring,
          show 1 + (a + t) - -(m : ℂ) = a + t + m + 1 by ring] using
          generalizedHypergeometric_dougall_5F4_terminating m (a + t) c d hb)
    simpa [L, R, add_comm, add_assoc, add_left_comm, sub_eq_add_neg] using h
  simpa only [L, R, add_zero] using eq_of_punctured_eventuallyEq hL hR he

/-- Dougall's balanced terminating seven-over-six sum in the canceled convention.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.5.1, p. 147. -/
theorem sum_veryWellPoised_dougall (a b c d e : ℂ) (m : ℕ)
    (hbalance : 2 * a + 1 = b + c + d + e - m)
    (hregular : ∀ u ∈ ({1 + a - b, 1 + a - c, 1 + a - d, 1 + a - e,
      1 + a + m, 1 + a - b - c - d} : Multiset ℂ), ∀ k ≤ m, pochhammer u k ≠ 0) :
    ∑ k ∈ range (m + 1), VeryWellPoised.coefficient a {b, c, d, e, -(m : ℂ)} k =
      pochhammer (1 + a) m * pochhammer (1 + a - b - c) m *
        pochhammer (1 + a - b - d) m * pochhammer (1 + a - c - d) m /
        (pochhammer (1 + a - b) m * pochhammer (1 + a - c) m *
          pochhammer (1 + a - d) m * pochhammer (1 + a - b - c - d) m) := by
  let E (t : ℂ) := e + 2 * t
  let L (t : ℂ) := ∑ k ∈ range (m + 1),
    VeryWellPoised.coefficient (a + t) {b, c, d, E t, -(m : ℂ)} k
  let R (t : ℂ) := pochhammer (1 + (a + t)) m * pochhammer (1 + (a + t) - b - c) m *
        pochhammer (1 + (a + t) - b - d) m * pochhammer (1 + (a + t) - c - d) m /
        (pochhammer (1 + (a + t) - b) m * pochhammer (1 + (a + t) - c) m *
          pochhammer (1 + (a + t) - d) m * pochhammer (1 + (a + t) - b - c - d) m)
  have hD : pochhammer (1 + a - b) m * pochhammer (1 + a - c) m *
      pochhammer (1 + a - d) m * pochhammer (1 + a - b - c - d) m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hregular _ (by simp) m le_rfl) (hregular _ (by simp) m le_rfl))
      (hregular _ (by simp) m le_rfl)) (hregular _ (by simp) m le_rfl)
  have hL : ContinuousAt L 0 := by
    refine continuousAt_wellPoised_sum (a := fun t => a + t)
      (b := {fun _ => b, fun _ => c, fun _ => d, E, fun _ => -(m : ℂ)}) (by fun_prop) ?_ m ?_
    · intro f hf
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact continuousAt_const | dsimp only [E]; fun_prop
    · have hreg : ∀ u ∈ ({1 + a - b, 1 + a - c, 1 + a - d, 1 + a - e,
          1 + a + m} : Multiset ℂ), ∀ k ≤ m, pochhammer u k ≠ 0 := by
        intro u hu
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;> exact hregular _ (by simp)
      simpa only [evaluateParameters, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, E, mul_zero, add_zero, sub_neg_eq_add] using
        pochhammerProduct_ne_zero_of_each hreg
  have hR : ContinuousAt R 0 := by
    dsimp only [R]
    fun_prop (disch := simpa only [add_zero] using hD)
  have he : L =ᶠ[𝓝[≠] 0] R := by
    filter_upwards [
      eventually_regular_wellPoised_affine (a / 2) (1 / 2) (by norm_num),
      eventually_regular_wellPoised_affine (1 + a - b) 1 one_ne_zero,
      eventually_regular_wellPoised_affine (1 + a - c) 1 one_ne_zero,
      eventually_regular_wellPoised_affine (1 + a - d) 1 one_ne_zero,
      eventually_regular_wellPoised_affine (1 + a - e) (-1) (by norm_num),
      eventually_regular_wellPoised_affine (1 + a + m) 1 one_ne_zero] with t h₀ hb hc hd he hm
    have h₀' : ∀ n : ℕ, (a + t) / 2 ≠ -(n : ℂ) := by
      convert h₀ using 2; ring
    have hreg : LowerParametersRegular
        {(a + t) / 2, a + t - b + 1, a + t - c + 1, a + t - d + 1,
          a + t - E t + 1, a + t + m + 1} := by
      intro u hu
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h₀'
      · convert hb using 2; ring
      · convert hc using 2; ring
      · convert hd using 2; ring
      · dsimp only [E]; convert he using 2; ring
      · convert hm using 2; ring
    have hbal : 2 * (a + t) + 1 = b + c + d + E t - m := by
      dsimp only [E]
      linear_combination hbalance
    have h := (wellPoised_sum_eq_truncated (b := {b, c, d, E t, -(m : ℂ)}) (m := m) h₀').trans
      (by
        simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          show 1 + (a + t) - b = a + t - b + 1 by ring,
          show 1 + (a + t) - c = a + t - c + 1 by ring,
          show 1 + (a + t) - d = a + t - d + 1 by ring,
          show 1 + (a + t) - E t = a + t - E t + 1 by ring,
          show 1 + (a + t) - -(m : ℂ) = a + t + m + 1 by ring] using
          generalizedHypergeometric_dougall_7F6 m (a + t) b c d (E t) hbal hreg)
    simpa [L, R, add_comm, add_assoc, add_left_comm, sub_eq_add_neg] using h
  simpa only [L, R, E, mul_zero, add_zero] using eq_of_punctured_eventuallyEq hL hR he


/-- Whipple's terminating `7F6` transformation with the central `a/2` factor canceled.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.4.4, pp. 145–146. The removable central value
`a=0` is retained;
all lower-parameter exclusions stop at the terminating degree. -/
theorem sum_veryWellPoised_whipple (m : ℕ) (a b c d e : ℂ)
    (hleft : ∀ k ≤ m,
      pochhammerProduct {1 + a - b, 1 + a - c, 1 + a - d,
        1 + a - e, 1 + a + m} k ≠ 0)
    (hright : ∀ k ≤ m,
      pochhammerProduct {1 + a - b, 1 + a - c, d + e - a - m} k ≠ 0) :
    (∑ k ∈ range (m + 1), VeryWellPoised.coefficient a {b, c, d, e, -(m : ℂ)} k) =
      pochhammer (1 + a) m * pochhammer (1 + a - d - e) m /
        (pochhammer (1 + a - d) m * pochhammer (1 + a - e) m) *
          generalizedHypergeometricTruncated m {1 + a - b - c, d, e, -(m : ℂ)}
            {1 + a - b, 1 + a - c, d + e - a - m} 1 := by
  let L (t : ℂ) := ∑ k ∈ range (m + 1),
    VeryWellPoised.coefficient (a + t) {b, c, d, e, -(m : ℂ)} k
  let P (t : ℂ) := pochhammer (a + t + 1) m * pochhammer (a + t - d - e + 1) m /
    (pochhammer (a + t - d + 1) m * pochhammer (a + t - e + 1) m)
  let A : Multiset (ℂ → ℂ) :=
    {fun t => a + t - b - c + 1, fun _ => d, fun _ => e, fun _ => -(m : ℂ)}
  let B : Multiset (ℂ → ℂ) :=
    {fun t => a + t - b + 1, fun t => a + t - c + 1, fun t => d + e - (a + t) - m}
  let R (t : ℂ) :=
    P t * generalizedHypergeometricTruncated m (evaluateParameters A t) (evaluateParameters B t) 1
  have hL : ContinuousAt L 0 := by
    refine continuousAt_wellPoised_sum (a := fun t => a + t)
      (b := {fun _ => b, fun _ => c, fun _ => d, fun _ => e, fun _ => -(m : ℂ)})
      (by fun_prop) ?_ m ?_
    · intro f hf
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact continuousAt_const
    · simpa only [evaluateParameters, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, add_zero, sub_neg_eq_add] using hleft
  have hD (u : ℂ) (hu : u ∈ {1 + a - b, 1 + a - c, 1 + a - d, 1 + a - e, 1 + a + m}) :
      pochhammer u m ≠ 0 := pochhammer_ne_zero_of_mem_product (hleft m le_rfl) hu
  have hP : ContinuousAt P 0 := by
    have h : pochhammer (1 + a - d) m * pochhammer (1 + a - e) m ≠ 0 :=
      mul_ne_zero (hD _ (by simp)) (hD _ (by simp))
    dsimp only [P]
    fun_prop (disch := simpa only [add_zero, show a - d + 1 = 1 + a - d by ring,
      show a - e + 1 = 1 + a - e by ring] using h)
  have hR : ContinuousAt R 0 := hP.mul (continuousAt_truncated_evaluated (a := A) (b := B)
    (by intro f hf; simp [A] at hf; rcases hf with rfl | rfl | rfl | rfl <;> fun_prop)
    (by intro f hf; simp [B] at hf; rcases hf with rfl | rfl | rfl <;> fun_prop)
    (by simpa only [B, evaluateParameters, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, add_zero, show a - b + 1 = 1 + a - b by ring,
      show a - c + 1 = 1 + a - c by ring] using hright))
  have he : L =ᶠ[𝓝[≠] 0] R := by
    filter_upwards [
      eventually_regular_wellPoised_affine (a / 2) (1 / 2) (by norm_num),
      eventually_regular_wellPoised_affine (1 + a - b) 1 one_ne_zero,
      eventually_regular_wellPoised_affine (1 + a - c) 1 one_ne_zero,
      eventually_regular_wellPoised_affine (1 + a - d) 1 one_ne_zero,
      eventually_regular_wellPoised_affine (1 + a - e) 1 one_ne_zero,
      eventually_regular_wellPoised_affine (1 + a + m) 1 one_ne_zero,
      eventually_regular_wellPoised_affine (d + e - a - m) (-1) (by norm_num)]
      with t h₀ hb hc hd he hm hY
    have h₀' : ∀ n : ℕ, (a + t) / 2 ≠ -(n : ℂ) := by
      convert h₀ using 2; ring
    have hreg : ∀ u ∈ [(a + t) / 2, a + t - b + 1, a + t - c + 1,
        a + t - d + 1, a + t - e + 1, a + t + m + 1, d + e - (a + t) - m],
        ∀ n : ℕ, u ≠ -(n : ℂ) := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h₀'
      · convert hb using 2; ring
      · convert hc using 2; ring
      · convert hd using 2; ring
      · convert he using 2; ring
      · convert hm using 2; ring
      · convert hY using 2; ring
    change L t = R t
    dsimp only [L]
    rw [wellPoised_sum_eq_truncated (m := m) h₀']
    have h := whipple_7F6 (a := a + t) (b := b) (c := c) (d := d) (e := e) m hreg
    simp only [R, P, A, B, evaluateParameters, generalizedHypergeometricTruncated,
      generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, one_pow, mul_one,
      show 1 + (a + t) - b = a + t - b + 1 by ring,
      show 1 + (a + t) - c = a + t - c + 1 by ring,
      show 1 + (a + t) - d = a + t - d + 1 by ring,
      show 1 + (a + t) - e = a + t - e + 1 by ring,
      show 1 + (a + t) - -(m : ℂ) = a + t + m + 1 by ring, mul_assoc] at h ⊢
    exact h
  simpa only [L, R, P, A, B, add_zero, evaluateParameters, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton,
    show a + 1 = 1 + a by ring, show a - d - e + 1 = 1 + a - d - e by ring,
    show a - d + 1 = 1 + a - d by ring, show a - e + 1 = 1 + a - e by ring,
    show a - b - c + 1 = 1 + a - b - c by ring, show a - b + 1 = 1 + a - b by ring,
    show a - c + 1 = 1 + a - c by ring] using eq_of_punctured_eventuallyEq hL hR he

/-- Bailey's terminating well-poised five-to-four transformation.
Andrews–Askey–Roy, *Special Functions*, Lemma 3.4.2, p. 144. Denominator regularity is required only
through termination. -/
theorem bailey_terminating_fiveFFour (a b c d : ℂ) (m : ℕ)
    (hleft : ∀ u ∈ ({1 + a - b, 1 + a - c, 1 + a - d, 1 + a + m} : Multiset ℂ),
      ∀ k ≤ m, pochhammer u k ≠ 0)
    (hright : ∀ u ∈ ({1 + a - b, 1 + a - c, d - a / 2 - m} : Multiset ℂ),
      ∀ k ≤ m, pochhammer u k ≠ 0)
    (hfactor : pochhammer (1 + a / 2) m ≠ 0) :
    generalizedHypergeometricTruncated m {a, b, c, d, -(m : ℂ)}
      {1 + a - b, 1 + a - c, 1 + a - d, 1 + a + m} 1 =
      pochhammer (1 + a) m * pochhammer (1 + a / 2 - d) m /
        (pochhammer (1 + a / 2) m * pochhammer (1 + a - d) m) *
          generalizedHypergeometricTruncated m {a / 2, 1 + a - b - c, d, -(m : ℂ)}
            {1 + a - b, 1 + a - c, d - a / 2 - m} 1 := by
  have h₁ : 1 + a - a / 2 = 1 + a / 2 := by ring
  have h₂ : d + a / 2 - a - (m : ℂ) = d - a / 2 - m := by ring
  have h₃ : 1 + a - d - a / 2 = 1 + a / 2 - d := by ring
  have hff (k : ℕ) (hk : k ≤ m) : pochhammer (1 + a / 2) k ≠ 0 :=
    pochhammer_ne_zero_of_le hk hfactor
  have hL : ∀ k ≤ m, pochhammerProduct {1 + a - b, 1 + a - c, 1 + a - d,
      1 + a - a / 2, 1 + a + m} k ≠ 0 := by
    rw [h₁]
    apply pochhammerProduct_ne_zero_of_each
    intro u hu k hk
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact hleft _ (by simp) _ hk
    · exact hleft _ (by simp) _ hk
    · exact hleft _ (by simp) _ hk
    · exact hff _ hk
    · exact hleft _ (by simp) _ hk
  have hR : ∀ k ≤ m, pochhammerProduct {1 + a - b, 1 + a - c, d + a / 2 - a - m} k ≠ 0 := by
    rw [h₂]
    exact pochhammerProduct_ne_zero_of_each hright
  have h := sum_veryWellPoised_whipple m a b c d (a / 2) hL hR
  rw [h₁, h₂, h₃] at h
  have hup : ({1 + a - b - c, d, a / 2, -(m : ℂ)} : Multiset ℂ) =
      {a / 2, 1 + a - b - c, d, -(m : ℂ)} := by
    simp only [Multiset.insert_eq_cons]
    rw [Multiset.cons_swap d (a / 2), Multiset.cons_swap (1 + a - b - c) (a / 2)]
  rw [hup, mul_comm (pochhammer (1 + a - d) m)] at h
  rw [← h, generalizedHypergeometricTruncated]
  refine sum_congr rfl fun k hk => ?_
  have hkm := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [one_pow, mul_one]
  cases k with
  | zero => simp [generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero]
  | succ k =>
    rw [VeryWellPoised.coefficient, ite_eq_right k.succ_ne_zero, Nat.add_sub_cancel]
    simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      sub_neg_eq_add, h₁]
    rw [pochhammer_succ_left a]
    have hcentral : (a + 2 * ((k + 1 : ℕ) : ℂ)) * pochhammer (a / 2) (k + 1) /
        pochhammer (1 + a / 2) (k + 1) = a := by
      apply (div_eq_iff (hff _ hkm)).2
      simpa only [add_comm (a / 2) 1] using (pochhammer_half_relation a (k + 1)).symm
    let j := k + 1
    let T := pochhammer (a + 1) k * pochhammer b j * pochhammer c j *
        pochhammer d j * pochhammer (-(m : ℂ)) j /
      (pochhammer (1 + a - b) j * pochhammer (1 + a - c) j * pochhammer (1 + a - d) j *
        pochhammer (1 + a + m) j * j.factorial)
    calc
      _ = a * T := by
        dsimp only [T, j]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ = ((a + 2 * (j : ℂ)) * pochhammer (a / 2) j / pochhammer (1 + a / 2) j) * T := by
        dsimp only [j]
        rw [hcentral]
      _ = _ := by
        dsimp only [T, j]
        simp only [div_eq_mul_inv, mul_inv]
        ring

end DLMF.Hypergeometric
