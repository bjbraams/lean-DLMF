/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.BaileyIdentities
public import DLMF.QHypergeometric.Basic.Series
import DLMF.QHypergeometric.SixPhiFiveCleared
import DLMF.QHypergeometric.HigherSummations
import DLMF.QHypergeometric.SearsTransformation
import DLMF.QHypergeometric.PfaffSaalschutz
import DLMF.QSeries.QExponential
import DLMF.QSeries.Saalschutz
import DLMF.QHypergeometric.Basic.ShiftedFactorials
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Root-free very-well-poised basic series

Andrews, Askey and Roy, *Special Functions*, §12.3, pp. 586–589.
The canonical Bailey numerator `unitD` cancels `(1-a)` before evaluation,
so the series has its intended values at `a = 0` and `a = 1` and is independent
of a chosen square-root sign. Other upper parameters are nonzero when their
complementary quotients `aq/b` are interpreted analytically.
The Rogers summation follows from its fully cleared form and a geometric majorant;
its removable central parameters are retained.
Jackson's finite summation follows by continuity along a balanced parameter family.
-/

public noncomputable section

open Complex Filter Finset Set DLMF.QSeries
open scoped Topology

namespace DLMF.QHypergeometric.VeryWellPoised

/-- The root-free very-well-poised coefficient. Five extra upper parameters give `8W7`,
and three give `6W5`. Andrews–Askey–Roy, *Special Functions*, §12.3,
pp. 586–589. The apparent `1-a` denominator is canceled. -/
@[expose]
def coefficient (a : ℂ) (b : List ℂ) (q : ℂ) (n : ℕ) : ℂ :=
  DLMF.QSeries.Bailey.unitD a q n * DLMF.QHypergeometric.qPochhammerList b q n /
    (DLMF.QSeries.qPochhammer q q n *
      DLMF.QHypergeometric.qPochhammerList (b.map fun u => a * q / u) q n)

/-- The defining canceled coefficient formula. -/
theorem coefficient_def (a : ℂ) (b : List ℂ) (q : ℂ) (n : ℕ) :
    coefficient a b q n =
      DLMF.QSeries.Bailey.unitD a q n * DLMF.QHypergeometric.qPochhammerList b q n /
        (DLMF.QSeries.qPochhammer q q n *
          DLMF.QHypergeometric.qPochhammerList (b.map fun u => a * q / u) q n) := rfl

/-- The constant coefficient is one at every central parameter. -/
@[simp] theorem coefficient_zero (a : ℂ) (b : List ℂ) (q : ℂ) : coefficient a b q 0 = 1 := by
  induction b with
  | nil => simp [coefficient, DLMF.QSeries.Bailey.unitD, qPochhammerList]
  | cons u b ih =>
    simpa [coefficient, DLMF.QSeries.Bailey.unitD, qPochhammerList] using ih

/-- The very-well-poised series, with its canonical canceled coefficient convention.
Andrews–Askey–Roy, *Special Functions*, §12.3.
This totalized sum is used as an analytic value only when the series converges. -/
@[expose]
def value (a : ℂ) (b : List ℂ) (q z : ℂ) : ℂ :=
  ∑' n : ℕ, coefficient a b q n * z ^ n

/-- The defining series of the root-free value. -/
theorem value_def (a : ℂ) (b : List ℂ) (q z : ℂ) :
    value a b q z = ∑' n : ℕ, coefficient a b q n * z ^ n := rfl

/-- At the argument zero the root-free series has value one. -/
@[simp] theorem value_zero (a : ℂ) (b : List ℂ) (q : ℂ) : value a b q 0 = 1 := by
  rw [value, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- The central parameter one has the canceled factor `1+q^n` at positive degree.
Andrews–Askey–Roy, *Special Functions*, §12.3. -/
theorem coefficient_one {q : ℂ} (hq : ‖q‖ < 1) (b : List ℂ) (n : ℕ) :
    coefficient 1 b q n = if n = 0 then 1 else
      (1 + q ^ n) * DLMF.QHypergeometric.qPochhammerList b q n /
        DLMF.QHypergeometric.qPochhammerList (b.map fun u => q / u) q n := by
  cases n with
  | zero => simp
  | succ n =>
    have hQ := qPochhammer_self_ne_zero hq (n + 1)
    simp only [coefficient, DLMF.QSeries.Bailey.unitD, one_mul, Nat.succ_ne_zero,
      ite_false]
    rw [qPochhammer_succ] at hQ ⊢
    have hfactor : 1 - q ^ (2 * (n + 1)) = (1 - q * q ^ n) * (1 + q ^ (n + 1)) := by
      ring
    rw [hfactor]
    have hQ0 := left_ne_zero_of_mul hQ
    have hQ1 := right_ne_zero_of_mul hQ
    field_simp [hQ0, hQ1]

/-- The root-free coefficient is exactly the paired-square-root basic-series coefficient
where the latter is regular. Andrews–Askey–Roy, *Special Functions*, §12.3. Changing the square-root
sign just interchanges paired entries. -/
theorem qPhiTerm_eq_coefficient {a q : ℂ} (b : List ℂ) (z : ℂ) (n : ℕ)
    (hregular : n = 0 ∨ (a ≠ 1 ∧
      DLMF.QSeries.qPochhammer (sqrt a) q n *
        DLMF.QSeries.qPochhammer (-sqrt a) q n ≠ 0)) :
    qPhiTerm ([a, q * sqrt a, -q * sqrt a] ++ b)
      ([sqrt a, -sqrt a] ++ b.map (fun u => a * q / u)) q z n =
      coefficient a b q n * z ^ n := by
  have h := veryWellPoised_factor_eq_unitD n hregular
  simp only [qPhiTerm, qPhiExponent, List.length_append, List.length_cons,
    List.length_nil, List.length_map, Nat.cast_add, Nat.cast_one, zero_add]
  simp only [qPochhammerList, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h ⊢
  have he : (1 : ℤ) + (1 + 1 + b.length) - (1 + 1 + 1 + b.length) = 0 := by omega
  rw [he, zpow_zero, mul_one]
  rw [coefficient, qPochhammerList, qPochhammerList]
  rw [← h]
  ring

/-- Rogers's nonterminating very-well-poised summation in the canceled convention.
Andrews–Askey–Roy, *Special Functions*, equation (12.3.6), pp. 588–589. This includes `a=0,1`; no
regularity of either
square-root parameter is required. -/
theorem hasSum_six_phi_five {a b c d q : ℂ} (hqzero : q ≠ 0) (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hlower : QDenominatorRegular [a * q / b, a * q / c, a * q / d] q)
    (hconv : ‖a * q / (b * c * d)‖ < 1) :
    HasSum (fun n : ℕ => coefficient a [b, c, d] q n * (a * q / (b * c * d)) ^ n)
      (DLMF.QHypergeometric.qPochhammerListInf [a * q, a * q / (b * c),
        a * q / (b * d), a * q / (c * d)] q /
        DLMF.QHypergeometric.qPochhammerListInf [a * q / b, a * q / c, a * q / d,
          a * q / (b * c * d)] q) := by
  let D := qPochhammerInf (a * q / b) q * qPochhammerInf (a * q / c) q *
    qPochhammerInf (a * q / d) q
  have hD0 (u : ℂ) (hu : u ∈ [a * q / b, a * q / c, a * q / d]) :
      qPochhammerInf u q ≠ 0 := qPochhammerInf_ne_zero hq
        (fun j hj => hlower u hu j (sub_eq_zero.mp hj).symm)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (hD0 _ (by simp))
    (hD0 _ (by simp))) (hD0 _ (by simp))
  have hfinite (u : ℂ) (hu : u ∈ [a * q / b, a * q / c, a * q / d]) (n : ℕ) :
      qPochhammer u q n ≠ 0 :=
    qPochhammer_ne_zero_of_mem_qDenominatorRegular hq hlower hu n
  have hterm (n : ℕ) :
      D⁻¹ * SixPhiFiveCleared.term b c d q a n =
        coefficient a [b, c, d] q n * (a * q / (b * c * d)) ^ n := by
    have hmul : SixPhiFiveCleared.term b c d q a n =
        D * (coefficient a [b, c, d] q n * (a * q / (b * c * d)) ^ n) := by
      unfold SixPhiFiveCleared.term SixPhiFiveCleared.coefficient coefficient
      dsimp only [D]
      rw [qPochhammerInf_mul_qPochhammer hq n (a := a * q / b),
        qPochhammerInf_mul_qPochhammer hq n (a := a * q / c),
        qPochhammerInf_mul_qPochhammer hq n (a := a * q / d)]
      simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      field_simp [hfinite (a * q / b) (by simp) n,
        hfinite (a * q / c) (by simp) n, hfinite (a * q / d) (by simp) n,
        qPochhammer_self_ne_zero hq n]
    rw [hmul, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
  have hmajor := SixPhiFiveCleared.exists_norm_term_le hq b c d (norm_nonneg a)
  obtain ⟨M, hM, hbound⟩ := hmajor
  have hconv' : ‖a‖ * ‖q / (b * c * d)‖ < 1 := by
    simpa only [show a * q / (b * c * d) = a * (q / (b * c * d)) by ring,
      norm_mul] using hconv
  have hs : Summable (SixPhiFiveCleared.term b c d q a) :=
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hconv').mul_left M)
      (fun n => hbound a le_rfl n)
  have he := hs.hasSum
  rw [SixPhiFiveCleared.tsum_term_eq_productSide hqzero hq
    (by rwa [norm_div, div_lt_one (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hb hc) hd))]
      at hconv)] at he
  have hmul := he.mul_left D⁻¹
  simp_rw [hterm] at hmul
  convert hmul using 1
  unfold SixPhiFiveCleared.productSide
  simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  dsimp only [D]
  ring



/-- Jackson's cleared sum when the paired square-root factors and final denominator are regular. -/
private lemma sum_eight_phi_seven_mul_denominator_of_regular {a b c d e q : ℂ}
    (hqzero : q ≠ 0) (hq : ‖q‖ < 1) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (n : ℕ)
    (hbal : a ^ 2 * q ^ (n + 1) = b * c * d * e)
    (hlower : QDenominatorRegularThrough
      [a * q / b, a * q / c, a * q / d, a * q / e, a * q ^ (n + 1)] q n)
    (hs : qPochhammer a (q ^ 2) n ≠ 0)
    (hfinal : qPochhammerList [a * q / b, a * q / c, a * q / d,
      a * q / (b * c * d)] q n ≠ 0) :
    (∑ k ∈ range (n + 1), coefficient a [b, c, d, e, q ^ (-(n : ℤ))] q k * q ^ k) *
        qPochhammerList [a * q / b, a * q / c, a * q / d,
          a * q / (b * c * d)] q n =
      qPochhammerList [a * q, a * q / (b * c), a * q / (b * d),
        a * q / (c * d)] q n := by
  have hsqrt : (Complex.sqrt a) ^ 2 = a := by
    rw [Complex.sqrt, ← Complex.cpow_nat_mul]
    norm_num
  have hS : qPochhammer (Complex.sqrt a) q n *
      qPochhammer (-Complex.sqrt a) q n ≠ 0 := by
    rwa [← qPochhammer_squared, hsqrt]
  have hbal' : a ^ 2 * q = b * c * d * e * q ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n hqzero)).mpr
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hbal
  have hsum := jackson_eight_phi_seven hqzero hq n
    (mul_ne_zero (mul_ne_zero hb hc) hd) he hbal' (by
      simpa only [QDenominatorRegularThrough, qPochhammerList, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_ne_zero_iff] using
        And.intro (left_ne_zero_of_mul hS) (And.intro (right_ne_zero_of_mul hS) hlower))
  rw [PfaffSaalschutz.qPhi_eq_sum_of_mem hqzero n (by simp)] at hsum
  have hterm (k : ℕ) (hk : k ∈ range (n + 1)) :
      qPhiTerm [a, q * Complex.sqrt a, -q * Complex.sqrt a, b, c, d, e,
        q ^ (-(n : ℤ))]
        [Complex.sqrt a, -Complex.sqrt a, a * q / b, a * q / c, a * q / d,
          a * q / e, a * q ^ (n + 1)] q q k =
      coefficient a [b, c, d, e, q ^ (-(n : ℤ))] q k * q ^ k := by
    have hkN : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    have harg : a * q / q ^ (-(n : ℤ)) = a * q ^ (n + 1) := by
      simp only [zpow_neg, zpow_natCast, div_inv_eq_mul, pow_succ]
      ring
    have hregular : k = 0 ∨ (a ≠ 1 ∧ qPochhammer (Complex.sqrt a) q k *
        qPochhammer (-Complex.sqrt a) q k ≠ 0) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact Or.inl rfl
      · right
        refine ⟨?_, mul_ne_zero
          (qPochhammer_ne_zero_of_le (left_ne_zero_of_mul hS) hkN)
          (qPochhammer_ne_zero_of_le (right_ne_zero_of_mul hS) hkN)⟩
        have h1 := qPochhammer_ne_zero_of_le hs (show 1 ≤ n by omega)
        intro ha
        apply h1
        simp only [qPochhammer_one, ha, sub_self]
    simpa only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, harg] using
      qPhiTerm_eq_coefficient [b, c, d, e, q ^ (-(n : ℤ))] q k hregular
  rw [sum_congr rfl hterm] at hsum
  exact (eq_div_iff hfinal).mp hsum

/-- A finite shifted factorial in a varying linear parameter is nonzero in a punctured
neighborhood of any point. -/
private lemma eventually_qPochhammer_mul_ne_zero (a c q : ℂ) (n : ℕ) :
    ∀ᶠ t in 𝓝[≠] a, qPochhammer (t * c) q n ≠ 0 := by
  have hne (x : ℂ) : ∀ᶠ t in 𝓝[≠] a, t ≠ x := by
    by_cases hx : a = x
    · subst x
      exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht => ht)
    · exact nhdsWithin_le_nhds (continuousAt_id.eventually_ne hx)
  have hev : ∀ᶠ t in 𝓝[≠] a, ∀ j ∈ range n, t ≠ (c * q ^ j)⁻¹ :=
    (eventually_all_finset _).mpr fun j _ => hne _
  filter_upwards [hev] with t ht
  rw [qPochhammer_eq_prod, prod_ne_zero_iff]
  intro j hj hzero
  apply ht j hj
  apply eq_inv_of_mul_eq_one_left
  linear_combination -hzero

attribute [local fun_prop] DLMF.QSeries.Bailey.continuous_unitD continuous_qPochhammer


/-- Jackson's finite summation with the central removable value retained.
Andrews–Askey–Roy, *Special Functions*, equation (12.3.5), pp. 588–589. Only denominators through
the terminating index
are excluded. Clearing the final quotient retains its removable specializations. -/
theorem sum_eight_phi_seven_mul_denominator {a b c d e q : ℂ}
    (hqzero : q ≠ 0) (hq : ‖q‖ < 1) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (n : ℕ)
    (hbal : a ^ 2 * q ^ (n + 1) = b * c * d * e)
    (hlower : QDenominatorRegularThrough
      [a * q / b, a * q / c, a * q / d, a * q / e, a * q ^ (n + 1)] q n) :
    (∑ k ∈ Finset.range (n + 1),
      coefficient a [b, c, d, e, q ^ (-(n : ℤ))] q k * q ^ k) *
        qPochhammerList [a * q / b, a * q / c, a * q / d,
          a * q / (b * c * d)] q n =
      qPochhammerList [a * q, a * q / (b * c), a * q / (b * d),
        a * q / (c * d)] q n := by
  have hbcd : b * c * d ≠ 0 := mul_ne_zero (mul_ne_zero hb hc) hd
  let E : ℂ → ℂ := fun t => t ^ 2 * q ^ (n + 1) / (b * c * d)
  have hE : E a = e := by
    dsimp only [E]
    rw [div_eq_iff hbcd]
    linear_combination hbal
  have hE0 : E a ≠ 0 := by rwa [hE]
  have hEc : ContinuousAt E a := by fun_prop
  let L : ℂ → List ℂ := fun t =>
    [t * q / b, t * q / c, t * q / d, t * q / E t, t * q ^ (n + 1)]
  let F : ℂ → ℂ := fun t =>
    qPochhammerList [t * q / b, t * q / c, t * q / d, t * q / (b * c * d)] q n
  let P : ℂ → ℂ := fun t =>
    qPochhammerList [t * q, t * q / (b * c), t * q / (b * d), t * q / (c * d)] q n
  let g : ℂ → ℂ := fun t =>
    (∑ k ∈ range (n + 1), coefficient t [b, c, d, E t, q ^ (-(n : ℤ))] q k * q ^ k) *
      F t - P t
  have hL : qPochhammerList (L a) q n ≠ 0 := by
    simpa only [L, hE, QDenominatorRegularThrough] using hlower
  have hQ (f : ℂ → ℂ) (hf : ContinuousAt f a) (k : ℕ) :
      ContinuousAt (fun t => qPochhammer (f t) q k) a :=
    (continuous_qPochhammer q k).continuousAt.comp hf
  have hLc (k : ℕ) : ContinuousAt (fun t => qPochhammerList (L t) q k) a := by
    simp only [L, qPochhammerList, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact (hQ _ ((continuousAt_id.mul_const q).div_const b) k).mul
      ((hQ _ ((continuousAt_id.mul_const q).div_const c) k).mul
      ((hQ _ ((continuousAt_id.mul_const q).div_const d) k).mul
      ((hQ _ ((continuousAt_id.mul_const q).div hEc hE0) k).mul
        (hQ _ (continuousAt_id.mul_const _) k))))
  have harg (t : ℂ) : t * q / q ^ (-(n : ℤ)) = t * q ^ (n + 1) := by
    simp only [zpow_neg, zpow_natCast, div_inv_eq_mul, pow_succ]
    ring
  have hg : ContinuousAt g a := by
    refine ContinuousAt.sub (ContinuousAt.mul ?_ ?_) ?_
    · refine tendsto_finsetSum _ fun k hk => ?_
      have hkN : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
      have hLk : qPochhammerList (L a) q k ≠ 0 := by
        dsimp only [L] at hL ⊢
        simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, mul_ne_zero_iff] at hL ⊢
        exact ⟨qPochhammer_ne_zero_of_le hL.1 hkN,
          qPochhammer_ne_zero_of_le hL.2.1 hkN,
          qPochhammer_ne_zero_of_le hL.2.2.1 hkN,
          qPochhammer_ne_zero_of_le hL.2.2.2.1 hkN,
          qPochhammer_ne_zero_of_le hL.2.2.2.2 hkN⟩
      have hden : qPochhammer q q k * qPochhammerList (L a) q k ≠ 0 :=
        mul_ne_zero (qPochhammer_self_ne_zero hq k) hLk
      have hnum : ContinuousAt (fun t => DLMF.QSeries.Bailey.unitD t q k *
          qPochhammerList [b, c, d, E t, q ^ (-(n : ℤ))] q k) a := by
        simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
        exact (DLMF.QSeries.Bailey.continuous_unitD q k).continuousAt.mul
          (continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.mul
            ((hQ E hEc k).mul continuousAt_const))))
      have hdenC : ContinuousAt (fun t => qPochhammer q q k *
          qPochhammerList (L t) q k) a := continuousAt_const.mul (hLc k)
      have hcoefficient : ContinuousAt (fun t =>
          coefficient t [b, c, d, E t, q ^ (-(n : ℤ))] q k) a := by
        simpa only [coefficient, List.map_cons, List.map_nil, harg, L] using
          hnum.div₀ hdenC hden
      exact hcoefficient.mul continuousAt_const
    · dsimp only [F]
      simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      fun_prop
    · dsimp only [P]
      simp only [qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      fun_prop
  have hev : g =ᶠ[𝓝[≠] a] fun _ => 0 := by
    have hS := eventually_qPochhammer_mul_ne_zero a 1 (q ^ 2) n
    have hF1 := eventually_qPochhammer_mul_ne_zero a (q / b) q n
    have hF2 := eventually_qPochhammer_mul_ne_zero a (q / c) q n
    have hF3 := eventually_qPochhammer_mul_ne_zero a (q / d) q n
    have hF4 := eventually_qPochhammer_mul_ne_zero a (q / (b * c * d)) q n
    filter_upwards [hS, hF1, hF2, hF3, hF4,
      nhdsWithin_le_nhds ((hLc n).eventually_ne hL),
      nhdsWithin_le_nhds (hEc.eventually_ne hE0)] with t htS ht1 ht2 ht3 ht4 htL htE
    have hFt : F t ≠ 0 := by
      simpa only [F, qPochhammerList, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, mul_ne_zero_iff, mul_div_assoc] using
          And.intro ht1 (And.intro ht2 (And.intro ht3 ht4))
    have hSt : qPochhammer t (q ^ 2) n ≠ 0 := by simpa only [mul_one] using htS
    have htbal : t ^ 2 * q ^ (n + 1) = b * c * d * E t := by
      dsimp only [E]
      field_simp
    have hsum := sum_eight_phi_seven_mul_denominator_of_regular
      hqzero hq hb hc hd htE n htbal htL hSt hFt
    exact sub_eq_zero.mpr hsum
  have hzero : g a = 0 := tendsto_nhds_unique
    (hg.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hev.symm)
  simpa only [g, F, P, hE, sub_eq_zero] using hzero


end DLMF.QHypergeometric.VeryWellPoised
