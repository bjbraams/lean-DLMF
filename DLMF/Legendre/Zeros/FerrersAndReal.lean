/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Legendre.Basic.Associated
public import DLMFMathlib.Analysis.ODE.Wronskian
import DLMF.Legendre.Connections
import DLMF.Legendre.IntegerTheory
import DLMF.Legendre.ZeroCounts
import DLMF.Legendre.ZeroTools
import DLMF.Legendre.Laplace
import DLMF.OrthogonalPolynomials.Legendre
import DLMF.Legendre.Associated.Wronskians
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMFMathlib.Analysis.ODE.SturmCount
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
public import DLMF.Legendre.Zeros.FerrersWronskian
import DLMF.Legendre.SturmComparison

/-!
# Real zeros of Ferrers and associated Legendre functions

Zero counts of the Ferrers function `𝖰^μ_ν` in `(-1, 1)` for real parameters
(DLMF §14.16(ii)), interlacing of the zeros of `𝖯^μ_ν` and `𝖰^μ_ν`, and the exterior zeros of
`𝑸^μ_ν` on `(1, ∞)` (DLMF §14.16(iii)). The zero counts of `𝖯^μ_ν` live in
`DLMF.Legendre.Zeros.FerrersWronskian`.

## Main definitions

* `InterlacesZeros`: separation of successive distinct zeros of two sets in both directions.
* `AssociatedPOneZero`: the condition of DLMF §14.16(iii) for `P^μ_ν` to have one zero in
  `(1, ∞)`.

## Main results

* `ferrersQ_nat_zero_count`: `𝖰_n` has `n + 1` zeros in `(-1, 1)`.
* `ferrersQ_zero_count_range`: the range and parity of the number of zeros of `𝖰^μ_ν`.
* `ferrersPQ_interlace`: the zeros of `𝖯^μ_ν` and `𝖰^μ_ν` interlace when their Wronskian is
  nonzero.
* `olverQ_no_exterior_zero`, `olverQ_at_most_one_exterior_zero`: `𝑸^μ_ν` has no zeros in
  `(1, ∞)` for `ν > -1`, and at most one for `ν < -1` (DLMF §14.16(iii)).

## Implementation notes

DLMF errata, all confirmed by counterexamples:
* The parity statement for the zeros of `𝖰^μ_ν` in DLMF §14.16(ii) fails for `μ < 0` (for
  example at `ν = -0.369`, `μ = -0.206`), so `ferrersQ_zero_count_range` asserts it for `μ ≥ 0`
  only.
* Case (b) of DLMF §14.16(iii) (`μ ≤ ν`, `μ` nonintegral, `⌊μ⌋` odd) needs `μ > 0`: for
  `μ < 0`, `P^μ_ν > 0` on `(1, ∞)` (for example at `ν = 0.184`, `μ = -0.088`).

Degenerate cases are excluded explicitly: identically zero solutions in the count theorems and
proportional solutions in `ferrersPQ_interlace`. Helper names live in the namespace `FerrersZeros`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Legendre

attribute [local instance] Classical.propDecidable

/-- DLMF 14.16(ii): the n+1 zeros of Q_n. -/
theorem ferrersQ_nat_zero_count (n : ℕ) :
    Set.Finite (ferrersZeroSet true n 0) ∧ (ferrersZeroSet true n 0).ncard=n+1 := by
  obtain ⟨x, hxm, hxI, hxz⟩ := DLMF.OrthogonalPolynomials.legendrePolynomialP_zeros_Ioo n
  have hr := FerrersZeros.nat_regular n
  have hpz : ∀ t ∈ Ioo (-1:ℝ) 1, FerrersZeros.reFerrersP n 0 t = 0 ↔ ∃ i, t = x i := by
    intro t ht
    rw [← ofReal_eq_zero, FerrersZeros.nat_reFerrersP_eq n ht, hxz]
    simp only [ofReal_inj]
  have hW : ∀ t ∈ Ioo (-1:ℝ) 1,
      0 < FerrersZeros.reFerrersP n 0 t * FerrersZeros.reDerivFerrersQ n 0 t -
          FerrersZeros.reFerrersQ n 0 t * FerrersZeros.reDerivFerrersP n 0 t := fun t ht => by
    rw [FerrersZeros.nat_wronskian n ht]; exact one_div_pos.mpr (by nlinarith [ht.1, ht.2])
  have hqx : ∀ i, FerrersZeros.reFerrersQ n 0 (x i) ≠ 0 := by
    intro i h
    have := hW (x i) (hxI i)
    rw [(hpz _ (hxI i)).mpr ⟨i, rfl⟩, h] at this
    simp at this
  have hP : ∀ t ∈ Ioo (-1:ℝ) 1,
      HasDerivAt (FerrersZeros.reFerrersP n 0) (FerrersZeros.reDerivFerrersP n 0 t) t :=
    fun t ht => (FerrersZeros.ferrersP_data n 0 ht).1
  have hQ : ∀ t ∈ Ioo (-1:ℝ) 1,
      HasDerivAt (FerrersZeros.reFerrersQ n 0) (FerrersZeros.reDerivFerrersQ n 0 t) t :=
    fun t ht => (FerrersZeros.ferrersQ_data ht).1
  -- `p ≠ 0` between consecutive zeros
  have hgap : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 1 → (∀ i, x i ∉ Ioo a b) →
      ∀ t ∈ Ioo a b, FerrersZeros.reFerrersP n 0 t ≠ 0 := by
    intro a b ha hb hx t ht h0
    obtain ⟨i, rfl⟩ := (hpz t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).mp h0
    exact hx i ht
  let E : ℕ → ℝ := fun k => if k = 0 then -1 else if h : k - 1 < n then x ⟨k - 1, h⟩ else 1
  have E0 : E 0 = -1 := by simp [E]
  have Em : E (n + 1) = 1 := by simp [E]
  have Ek : ∀ k (hk : k < n), E (k + 1) = x ⟨k, hk⟩ := by intro k hk; simp [E, hk]
  have hset : ferrersZeroSet true n 0 =
      {y | y ∈ Ioo (E 0) (E (n + 1)) ∧ FerrersZeros.reFerrersQ n 0 y = 0} := by
    rw [E0, Em]
    ext y
    simp only [ferrersZeroSet, ite_true, mem_ofPred_eq]
    refine and_congr_right fun hy => ?_
    rw [(FerrersZeros.ferrersQ_data hy).2.1, ofReal_eq_zero]
  rw [hset]
  refine ODE.sturmCount_ncard_of_partition
      (P := fun y => FerrersZeros.reFerrersQ n 0 y = 0) ?_ ?_ ?_
  · intro k hk
    rcases k with _ | j
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [E0, Em]; norm_num
      · rw [E0, Ek 0 hn]; exact (hxI _).1
    · rw [Ek j (by omega)]
      rcases Nat.lt_or_ge (j + 1) n with h | h
      · rw [Ek (j + 1) h]; exact hxm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      · rw [show j + 1 + 1 = n + 1 by omega, Em]; exact (hxI _).2
  · intro k hk
    rcases k with _ | j
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [E0, show (0:ℕ) + 1 = 0 + 1 from rfl, Em]
        have hne := hgap le_rfl le_rfl fun i => i.elim0
        exact ODE.sturmCount_existsUnique_zero_of_signs hP hQ hW hne
          (by
            obtain ⟨y, hy, h⟩ := FerrersZeros.nat_neg_left 0 (d := 0) (by norm_num)
              fun t ht => hne t ⟨ht.1, ht.2.trans (by norm_num)⟩
            exact ⟨y, ⟨hy.1, hy.2.trans (by norm_num)⟩, h⟩)
          (by
            obtain ⟨y, hy, h⟩ := FerrersZeros.nat_pos_right 0 (c := 0) (by norm_num)
              fun t ht => hne t ⟨(by norm_num : (-1:ℝ) < 0).trans ht.1, ht.2⟩
            exact ⟨y, ⟨(by norm_num : (-1:ℝ) < 0).trans hy.1, hy.2⟩, h⟩)
      · rw [E0, Ek 0 hn]
        have hx0 := hxI ⟨0, hn⟩
        have hsub : Ioc (-1) (x ⟨0, hn⟩) ⊆ Ioo (-1:ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hx0.2⟩
        have hne := hgap le_rfl hx0.2.le fun i hi =>
          absurd (hxm.monotone (show (⟨0, hn⟩ : Fin n) ≤ i from Fin.le_def.mpr (Nat.zero_le _)))
            (not_le.mpr hi.2)
        exact ODE.sturmCount_existsUnique_zero_left (fun t ht => hP t (hsub ht))
          (fun t ht => hQ t (hsub ht)) (fun t ht => hW t (hsub ht))
          ((hpz _ hx0).mpr ⟨_, rfl⟩) hne (FerrersZeros.nat_neg_left n hx0 hne)
    · have hj : j < n := by omega
      rw [Ek j hj]
      have hxj := hxI ⟨j, hj⟩
      rcases Nat.lt_or_ge (j + 1) n with h | h
      · rw [Ek (j + 1) h]
        have hxj1 := hxI ⟨j + 1, h⟩
        have hlt : x ⟨j, hj⟩ < x ⟨j + 1, h⟩ := hxm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
        have hsub : Icc (x ⟨j, hj⟩) (x ⟨j + 1, h⟩) ⊆ Ioo (-1:ℝ) 1 :=
          Icc_subset_Ioo hxj.1 hxj1.2
        refine ODE.sturmCount_existsUnique_zero_between hlt (fun t ht => hP t (hsub ht))
          (fun t ht => hQ t (hsub ht)) (fun t ht => hW t (hsub ht)) ((hpz _ hxj).mpr ⟨_, rfl⟩)
          ((hpz _ hxj1).mpr ⟨_, rfl⟩) (hgap hxj.1.le hxj1.2.le fun i hi => ?_)
        have h1 := hxm.lt_iff_lt.mp hi.1
        have h2 := hxm.lt_iff_lt.mp hi.2
        rw [Fin.lt_def] at h1 h2
        simp only at h1 h2
        omega
      · rw [show j + 1 + 1 = n + 1 by omega, Em]
        have hsub : Ico (x ⟨j, hj⟩) 1 ⊆ Ioo (-1:ℝ) 1 := fun t ht => ⟨hxj.1.trans_le ht.1, ht.2⟩
        have hne := hgap hxj.1.le le_rfl fun i hi => by
          have h1 := hxm.lt_iff_lt.mp hi.1
          rw [Fin.lt_def] at h1
          simp only at h1
          omega
        exact ODE.sturmCount_existsUnique_zero_right (fun t ht => hP t (hsub ht))
          (fun t ht => hQ t (hsub ht)) (fun t ht => hW t (hsub ht))
          ((hpz _ hxj).mpr ⟨_, rfl⟩) hne (FerrersZeros.nat_pos_right n hxj hne)
  · intro k hk0 hkm
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Ek j (by omega)]
    exact hqx _

/-- Separation of successive distinct zeros in both directions. -/
@[expose]
def InterlacesZeros (S T : Set ℝ) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a < b → (¬∃ c ∈ S, a < c ∧ c < b) → ∃! c : ℝ, c ∈ T ∧ a < c ∧ c < b) ∧
      (∀ a ∈ T, ∀ b ∈ T, a < b → (¬∃ c ∈ T, a < c ∧ c < b) → ∃! c : ℝ, c ∈ S ∧ a < c ∧ c < b)

/-- The defining property of `InterlacesZeros`. -/
theorem interlacesZeros_iff (S T : Set ℝ) :
    InterlacesZeros S T ↔
      (∀ a ∈ S, ∀ b ∈ S, a < b → (¬∃ c ∈ S, a < c ∧ c < b) → ∃! c : ℝ, c ∈ T ∧ a < c ∧ c < b) ∧
          (∀ a ∈ T, ∀ b ∈ T, a < b → (¬∃ c ∈ T, a < c ∧ c < b) → ∃! c : ℝ, c ∈ S ∧ a < c ∧ c < b) :=
  Iff.rfl

/-- Interlacing on `(-1, 1)` from a positive Wronskian. -/
theorem FerrersZeros.interlace_of_wronskian {p p' q q' : ℝ → ℝ}
    (hp : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt p (p' x) x)
        (hq : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt q (q' x) x)
    (hw : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < p x * q' x - q x * p' x) {S T : Set ℝ}
    (hS : ∀ x, x ∈ S ↔ x ∈ Ioo (-1:ℝ) 1 ∧ p x = 0) (hT : ∀ x, x ∈ T ↔ x ∈ Ioo (-1:ℝ) 1 ∧ q x = 0) :
    InterlacesZeros S T := by
  have step : ∀ {f f' g g' : ℝ → ℝ} {A B : Set ℝ},
      (∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt f (f' x) x) → (∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt g (g' x) x) →
      (∀ x ∈ Ioo (-1:ℝ) 1, 0 < f x * g' x - g x * f' x) →
      (∀ x, x ∈ A ↔ x ∈ Ioo (-1:ℝ) 1 ∧ f x = 0) → (∀ x, x ∈ B ↔ x ∈ Ioo (-1:ℝ) 1 ∧ g x = 0) →
      ∀ a ∈ A, ∀ b ∈ A, a < b → (¬∃ c ∈ A, a < c ∧ c < b) → ∃! c : ℝ, c ∈ B ∧ a < c ∧ c < b := by
    intro f f' g g' A B hf hg hfg hA hB a ha b hb hab hgap
    have ha' := (hA a).mp ha
    have hb' := (hA b).mp hb
    have hsub : Icc a b ⊆ Ioo (-1:ℝ) 1 := Icc_subset_Ioo ha'.1.1 hb'.1.2
    obtain ⟨e, ⟨he, he0⟩, huniq⟩ := ODE.sturmCount_existsUnique_zero_between hab
      (fun x hx => hf x (hsub hx)) (fun x hx => hg x (hsub hx)) (fun x hx => hfg x (hsub hx))
      ha'.2 hb'.2 (fun x hx h0 => hgap ⟨x, (hA x).mpr ⟨hsub (Ioo_subset_Icc_self hx), h0⟩,
        hx.1, hx.2⟩)
    refine ⟨e, ⟨(hB e).mpr ⟨hsub (Ioo_subset_Icc_self he), he0⟩, he.1, he.2⟩, ?_⟩
    rintro y ⟨hy, hy1, hy2⟩
    exact huniq y ⟨⟨hy1, hy2⟩, ((hB y).mp hy).2⟩
  refine ⟨step hp hq hw hS hT, step (f := q) (g := fun x => -p x) (g' := fun x => -p' x) hq
    (fun x hx => (hp x hx).neg) (fun x hx => by have := hw x hx; linarith) hT
    (fun x => by rw [hS x, neg_eq_zero])⟩

/-- The Wronskian must be nonzero; degenerate proportional solutions do not interlace. -/
theorem ferrersPQ_interlace {ν μ : ℝ} (hr : LegendreQRegular ν μ)
    (hind : Gamma (ν+μ+1)/Gamma (ν-μ+1) ≠ 0) :
    InterlacesZeros (ferrersZeroSet false ν μ) (ferrersZeroSet true ν μ) := by
  set G := Real.Gamma (ν + μ + 1) / Real.Gamma (ν - μ + 1)
  have hG : G ≠ 0 := by
    intro h
    apply hind
    rw [show (ν : ℂ) + μ + 1 = ((ν + μ + 1 : ℝ) : ℂ) by push_cast; ring,
      show (ν : ℂ) - μ + 1 = ((ν - μ + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← ofReal_div]
    exact_mod_cast h
  have hS : ∀ x, x ∈ ferrersZeroSet false ν μ ↔ x ∈ Ioo (-1:ℝ) 1 ∧
      FerrersZeros.reFerrersP ν μ x = 0 := by
    intro x
    simp only [ferrersZeroSet, Bool.false_eq_true, ite_false, mem_ofPred_eq]
    refine and_congr_right fun hx => ?_
    rw [(FerrersZeros.ferrersP_data ν μ hx).2.1, ofReal_eq_zero]
  have hT : ∀ x, x ∈ ferrersZeroSet true ν μ ↔ x ∈ Ioo (-1:ℝ) 1 ∧
      FerrersZeros.reFerrersQ ν μ x = 0 := by
    intro x
    simp only [ferrersZeroSet, ite_true, mem_ofPred_eq]
    refine and_congr_right fun hx => ?_
    rw [(FerrersZeros.ferrersQ_data hx).2.1, ofReal_eq_zero]
  have hden : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
  rcases hG.lt_or_gt with hneg | hpos
  · refine FerrersZeros.interlace_of_wronskian (q := fun x => -FerrersZeros.reFerrersQ ν μ x)
        (q' := fun x => -FerrersZeros.reDerivFerrersQ ν μ x)
      (fun x hx => (FerrersZeros.ferrersP_data ν μ hx).1)
        (fun x hx => (FerrersZeros.ferrersQ_data hx).1.neg)
      (fun x hx => ?_) hS (fun x => by rw [hT x, neg_eq_zero])
    have := FerrersZeros.wronskian hr hx
    have : G / (1 - x ^ 2) < 0 := div_neg_of_neg_of_pos hneg (hden x hx)
    linarith
  · refine FerrersZeros.interlace_of_wronskian (fun x hx => (FerrersZeros.ferrersP_data ν μ hx).1)
      (fun x hx => (FerrersZeros.ferrersQ_data hx).1) (fun x hx => ?_) hS hT
    rw [FerrersZeros.wronskian hr hx]
    exact div_pos hpos (hden x hx)

/-- Count range and parity in DLMF 14.16(ii), on the nondegenerate domain. The parity statement
fails for `μ < 0` (at ν = −0.369, μ = −0.206 both cosines are positive but 𝖰^μ_ν > 0 on (−1, 1)),
so it is asserted for `0 ≤ μ` only (DLMF erratum). -/
theorem ferrersQ_zero_count_range {ν μ : ℝ} (hν : -1/2 ≤ ν) (hr : LegendreQRegular ν μ)
    (hind : Gamma (ν+μ+1)/Gamma (ν-μ+1) ≠ 0) :
    Set.Finite (ferrersZeroSet true ν μ) ∧ ∃ k : ℤ, k ∈ Finset.Icc (-1) 2 ∧
        ((ferrersZeroSet true ν μ).ncard:ℤ)=max (⌈ν-|μ|⌉:ℤ) 0+k ∧
        (0 ≤ μ → Real.cos (ν*π)*Real.cos (μ*π) < 0 → Even ((ferrersZeroSet true ν μ).ncard:ℤ)) ∧
        (0 ≤ μ → 0 < Real.cos (ν*π)*Real.cos (μ*π) → Odd ((ferrersZeroSet true ν μ).ncard:ℤ)) := by
  set G := Real.Gamma (ν + μ + 1) / Real.Gamma (ν - μ + 1)
  have hG : G ≠ 0 := by
    intro h
    apply hind
    rw [show (ν : ℂ) + μ + 1 = ((ν + μ + 1 : ℝ) : ℂ) by push_cast; ring,
      show (ν : ℂ) - μ + 1 = ((ν - μ + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← ofReal_div]
    exact_mod_cast h
  have hden : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
  have hW : ∀ x ∈ Ioo (-1:ℝ) 1, FerrersZeros.reFerrersP ν μ x * FerrersZeros.reDerivFerrersQ ν μ x -
      FerrersZeros.reFerrersQ ν μ x *
      FerrersZeros.reDerivFerrersP ν μ x ≠ 0 :=
    fun x hx => by rw [FerrersZeros.wronskian hr hx]; exact div_ne_zero hG (hden x hx).ne'
  have hZq : ferrersZeroSet true ν μ =
      {x | x ∈ Ioo (-1:ℝ) 1 ∧ FerrersZeros.reFerrersQ ν μ x = 0} := by
    ext x
    simp only [ferrersZeroSet, ite_true, mem_ofPred_eq]
    refine and_congr_right fun hx => ?_
    rw [(FerrersZeros.ferrersQ_data hx).2.1, ofReal_eq_zero]
  have hZp : ferrersZeroSet false ν μ =
      {x | x ∈ Ioo (-1:ℝ) 1 ∧ FerrersZeros.reFerrersP ν μ x = 0} :=
    FerrersZeros.ferrersZeroSet_false ν μ
  have hsubI : ∀ {a b : ℝ}, a ∈ Ioo (-1:ℝ) 1 → b ∈ Ioo (-1:ℝ) 1 → Icc a b ⊆ Ioo (-1:ℝ) 1 :=
    fun ha hb => Icc_subset_Ioo ha.1 hb.2
  -- the zeros of `𝖯^μ_ν`
  have hP : (ferrersZeroSet false ν μ).Finite ∧
      (max ⌈ν - |μ|⌉ 0).toNat ≤ (ferrersZeroSet false ν μ).ncard ∧
      (ferrersZeroSet false ν μ).ncard ≤ (max ⌈ν - |μ|⌉ 0).toNat + 1 := by
    rcases le_or_gt μ 0 with hμ | hμ
    · obtain ⟨h1, h2⟩ := ferrersP_nonpositive_order_zero_count hν hμ
      exact ⟨h1, h2.ge, h2.le.trans (Nat.le_succ _)⟩
    by_cases hint : ∃ m : ℕ, μ = m
    · obtain ⟨m, rfl⟩ := hint
      have hnd : ∃ x ∈ Ioo (-1:ℝ) 1, ferrersP ν m x ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have h0 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num, by norm_num⟩
        have hp0 : ∀ x ∈ Ioo (-1:ℝ) 1, FerrersZeros.reFerrersP ν m x = 0 := fun x hx => by
          simp [FerrersZeros.reFerrersP, hcon x hx]
        have hd0 : HasDerivAt (FerrersZeros.reFerrersP ν m) 0 0 :=
          (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioo_mem_nhds h0.1 h0.2) fun x hx => hp0 x hx)
        have := hW 0 h0
        rw [hp0 0 h0, (FerrersZeros.ferrersP_data ν m h0).1.unique hd0] at this
        simp at this
      have := FerrersZeros.posInt_zero_count hν m hnd
      rw [abs_of_pos hμ]
      exact ⟨this.1, this.2.ge, this.2.le.trans (Nat.le_succ _)⟩
    · push Not at hint
      have hsμ0 : Real.sin (μ * π) ≠ 0 := fun h => by
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
        have hk' : (k:ℝ) = μ := mul_right_cancel₀ Real.pi_ne_zero hk
        have hk0 : 0 ≤ k := by
          by_contra h'; push Not at h'
          have : (k:ℝ) < 0 := by exact_mod_cast h'
          linarith
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
        exact hint m (by rw [← hk']; push_cast; ring)
      have hc₁ : 2 * Real.sin (μ * π) / π ≠ 0 :=
        div_ne_zero (mul_ne_zero two_ne_zero hsμ0) Real.pi_ne_zero
      have hW₁ : ∀ x ∈ Ioo (-1:ℝ) 1, (1 - x ^ 2) *
          ((ferrersP ν (-μ:ℝ) x).re * FerrersZeros.reDerivFerrersP ν μ x -
          FerrersZeros.reFerrersP ν μ x * (deriv (ferrersP ν (-μ:ℝ)) x).re) = 2 *
              Real.sin (μ * π) / π :=
        fun x hx => by
          refine FerrersZeros.real_wronskian (f := fun t => (ferrersP ν (-μ:ℝ) t).re)
            (f' := fun t => (deriv (ferrersP ν (-μ:ℝ)) t).re) hx
                (LegendreSturm.ferrersP_real_data ν (-μ) hx).1
            (LegendreSturm.ferrersP_real_data ν (-μ) hx).2 (FerrersZeros.ferrersP_data ν μ hx).2.1
            (FerrersZeros.ferrersP_data ν μ hx).2.2 ?_
          have h := wronskian_ferrersP_neg_order_ferrersP (ν:ℂ) (μ:ℂ) hx
          rw [show -(μ:ℂ) = ((-μ:ℝ):ℂ) by push_cast; ring] at h
          rw [h]; push_cast; rw [div_div]
      have := ZeroCount.ferrers_count_bounds hμ.le hν
          (fun x hx => (FerrersZeros.ferrersP_data ν μ hx).1) hc₁ hW₁
      rw [hZp, abs_of_pos hμ]
      exact this
  set N := (max ⌈ν - |μ|⌉ 0).toNat
  have hN : (N : ℤ) = max ⌈ν - |μ|⌉ 0 := Int.toNat_of_nonneg (le_max_right _ _)
  obtain ⟨hPfin, hPlo, hPhi⟩ := hP
  rw [hZp] at hPfin hPlo hPhi
  -- the zeros of `𝖰^μ_ν` are separated by those of `𝖯^μ_ν` and conversely
  obtain ⟨hQfin, hQhi⟩ := ZeroCount.ncard_le_succ hPfin
    (T := {x | x ∈ Ioo (-1:ℝ) 1 ∧ FerrersZeros.reFerrersQ ν μ x = 0}) fun a ha b hb hab => by
      obtain ⟨e, he, he0⟩ :=
          ZeroCount.exists_zero_between (p := FerrersZeros.reFerrersP ν μ)
          (q := FerrersZeros.reFerrersQ ν μ) hab
        (fun x hx => (FerrersZeros.ferrersP_data ν μ (hsubI ha.1 hb.1 hx)).1)
        (fun x hx => (FerrersZeros.ferrersQ_data (hsubI ha.1 hb.1 hx)).1)
        (fun x hx => hW x (hsubI ha.1 hb.1 hx)) ha.2 hb.2
      exact ⟨e, ⟨hsubI ha.1 hb.1 (Ioo_subset_Icc_self he), he0⟩, he.1, he.2⟩
  obtain ⟨-, hQlo⟩ := ZeroCount.ncard_le_succ hQfin
    (T := {x | x ∈ Ioo (-1:ℝ) 1 ∧ FerrersZeros.reFerrersP ν μ x = 0}) fun a ha b hb hab => by
      obtain ⟨e, he, he0⟩ :=
          ZeroCount.exists_zero_between (p := FerrersZeros.reFerrersQ ν μ)
          (q := FerrersZeros.reFerrersP ν μ) hab
        (fun x hx => (FerrersZeros.ferrersQ_data (hsubI ha.1 hb.1 hx)).1)
        (fun x hx => (FerrersZeros.ferrersP_data ν μ (hsubI ha.1 hb.1 hx)).1)
        (fun x hx h0 => hW x (hsubI ha.1 hb.1 hx) (by linarith)) ha.2 hb.2
      exact ⟨e, ⟨hsubI ha.1 hb.1 (Ioo_subset_Icc_self he), he0⟩, he.1, he.2⟩
  rw [hZq]
  set n := {x | x ∈ Ioo (-1:ℝ) 1 ∧ FerrersZeros.reFerrersQ ν μ x = 0}.ncard
  refine ⟨hQfin, (n : ℤ) - N, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [← hN]; ring, ?_⟩
  -- the parity, for `μ ≥ 0`
  have hpar : 0 ≤ μ → Real.cos (ν * π) * Real.cos (μ * π) ≠ 0 →
      0 < -(Real.cos (μ * π) * Real.cos (ν * π)) * (-1) ^ n := by
    intro hμ hcc
    have hc₁ : Real.cos (μ * π) ≠ 0 := right_ne_zero_of_mul hcc
    have hc₂ : Real.cos (ν * π) ≠ 0 := left_ne_zero_of_mul hcc
    have hW₁ : ∀ x ∈ Ioo (-1:ℝ) 1, (1 - x ^ 2) *
        ((ferrersP ν (-μ:ℝ) x).re * FerrersZeros.reDerivFerrersQ ν μ x -
        FerrersZeros.reFerrersQ ν μ x * (deriv (ferrersP ν (-μ:ℝ)) x).re) =
            Real.cos (μ * π) := fun x hx => by
      refine FerrersZeros.real_wronskian (f := fun t => (ferrersP ν (-μ:ℝ) t).re)
        (f' := fun t => (deriv (ferrersP ν (-μ:ℝ)) t).re) hx
            (LegendreSturm.ferrersP_real_data ν (-μ) hx).1
        (LegendreSturm.ferrersP_real_data ν (-μ) hx).2 (FerrersZeros.ferrersQ_data hx).2.1
            (FerrersZeros.ferrersQ_data hx).2.2 ?_
      have h := wronskian_ferrersP_neg_order_ferrersQ (ν:ℂ) (μ:ℂ) hr hx
      rw [show -(μ:ℂ) = ((-μ:ℝ):ℂ) by push_cast; ring] at h
      rw [h]; push_cast; rfl
    have hW₂ : ∀ x ∈ Ioo (-1:ℝ) 1, (1 - x ^ 2) *
        ((ferrersP ν (-μ:ℝ) (-x)).re * FerrersZeros.reDerivFerrersQ ν μ x -
        FerrersZeros.reFerrersQ ν μ x * -(deriv (ferrersP ν (-μ:ℝ)) (-x)).re) =
            Real.cos (ν * π) := fun x hx => by
      refine FerrersZeros.real_wronskian (f := fun t => (ferrersP ν (-μ:ℝ) (-t)).re)
        (f' := fun t => -(deriv (ferrersP ν (-μ:ℝ)) (-t)).re) hx
        (FerrersZeros.reflect_data ν μ hx).1 (FerrersZeros.reflect_data ν μ hx).2
        (FerrersZeros.ferrersQ_data hx).2.1 (FerrersZeros.ferrersQ_data hx).2.2 ?_
      have h := ZeroCount.wronskian_ferrersP_reflect_ferrersQ (ν:ℂ) (μ:ℂ) hr hx
      rw [show -(μ:ℂ) = ((-μ:ℝ):ℂ) by push_cast; ring] at h
      rw [h]; push_cast; rfl
    exact ZeroCount.ferrers_parity hμ (fun x hx => (FerrersZeros.ferrersQ_data hx).1)
      (fun x hx h0 h1 => hW x hx (by rw [h0, h1]; ring)) hQfin hc₁ hc₂ hW₁ hW₂
  refine ⟨fun hμ hneg => ?_, fun hμ hpos => ?_⟩
  · have h := hpar hμ hneg.ne
    rcases Nat.even_or_odd n with he | ho
    · exact_mod_cast he.natCast
    · rw [ho.neg_one_pow] at h; nlinarith
  · have h := hpar hμ hpos.ne'
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow] at h; nlinarith
    · exact_mod_cast ho.natCast

/-- AssociatedPOneZero. DLMF 14.16(iii) case (b) (`μ ≤ ν`, μ non-integer, ⌊μ⌋ odd) needs `μ > 0`:
for `μ < 0`, P^μ_ν > 0 on (1, ∞) (both the behaviour at `x = 1`, with factor `1/Γ(1−μ) > 0`, and the
leading term at ∞ are positive), e.g. at ν = 0.184, μ = −0.088 (DLMF erratum).
-/
@[expose]
def AssociatedPOneZero (ν μ : ℝ) : Prop :=
  (0 < μ ∧ ν < μ ∧ (∀ n : ℤ, μ ≠ n) ∧ Real.sin ((μ-ν)*π)*Real.sin (μ*π) < 0) ∨
      (0 < μ ∧ μ ≤ ν ∧ (∀ n : ℤ, μ ≠ n) ∧ Odd (⌊μ⌋:ℤ))

/-- The defining property of `AssociatedPOneZero`. -/
theorem associatedPOneZero_iff (ν μ : ℝ) :
    AssociatedPOneZero ν μ ↔
      (0 < μ ∧ ν < μ ∧ (∀ n : ℤ, μ ≠ n) ∧ Real.sin ((μ-ν)*π)*Real.sin (μ*π) < 0) ∨
          (0 < μ ∧ μ ≤ ν ∧ (∀ n : ℤ, μ ≠ n) ∧ Odd (⌊μ⌋:ℤ)) := Iff.rfl

/-- A complex sum of nonnegative real terms with positive leading term is nonzero. -/
theorem FerrersZeros.ne_zero_of_hasSum {f : ℕ → ℝ} {S : ℂ} (h : HasSum (fun k => (f k : ℂ)) S)
    (hf : ∀ k, 0 ≤ f k) (h0 : 0 < f 0) : S ≠ 0 := by
  have hr : HasSum f S.re := by simpa using Complex.reCLM.hasSum h
  intro hS
  rw [hS, zero_re] at hr
  have := le_hasSum hr 0 fun j _ => hf j
  linarith

/-- The regularized Gauss series is positive for positive parameters on `(0, 1)`. -/
theorem FerrersZeros.regularizedGaussHypergeometric_ne_zero {a b c w : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c)
    (hw0 : 0 ≤ w) (hw1 : w < 1) : regularizedGaussHypergeometric a b c w ≠ 0 := by
  have hw : ‖(w : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]; exact hw1
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw]
  have hG : ∀ n : ℕ, 0 < Real.Gamma (c + n) := fun n => Real.Gamma_pos_of_pos (by positivity)
  refine FerrersZeros.ne_zero_of_hasSum (f := fun n => (ascPochhammer ℝ n).eval a *
    (ascPochhammer ℝ n).eval b * w ^ n / n.factorial * (Real.Gamma (c + n))⁻¹)
    ((hasSum_regularizedGaussHypergeometricFun _ _ _ hw).congr_fun fun n => ?_) (fun n => ?_) ?_
  · rw [ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal,
      show (c : ℂ) + n = ((c + n : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    push_cast; ring
  · have := ascPochhammer_pos n a ha
    have := ascPochhammer_pos n b hb
    have := hG n
    positivity
  · have := hG 0
    simp only [ascPochhammer_zero, Polynomial.eval_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Nat.cast_zero, add_zero]
    positivity

/-- For `ν > -1`, `μ ≥ 0` and `x > 1`, Olver's function `olverQ ν μ x` does not vanish. -/
theorem FerrersZeros.olverQ_ne_zero_of_nonneg {ν μ : ℝ} (hν : -1 < ν) (hμ : 0 ≤ μ)
    {x : ℝ} (hx : 1 < x) :
    olverQ ν μ x ≠ 0 := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
  unfold olverQ legendreBranchPower
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (2 : ℂ) ^ ((ν : ℂ) + 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hxp : (x : ℂ) ^ ((ν : ℂ) + μ + 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  have hw : (1 : ℂ) / (x : ℂ) ^ 2 = ((1 / x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hF := FerrersZeros.regularizedGaussHypergeometric_ne_zero (a := (ν + μ + 2) / 2)
      (b := (ν + μ + 1) / 2)
    (c := ν + 3 / 2) (w := 1 / x ^ 2) (by linarith) (by linarith) (by linarith) (by positivity)
    (by rw [div_lt_one (by positivity)]; nlinarith)
  push_cast at hF
  rw [hw]
  push_cast
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hπ (exp_ne_zero _)) (mul_ne_zero h2 hxp)) hF

/-- DLMF 14.16(iii): no exterior zeros for degree greater than minus one. -/
theorem olverQ_no_exterior_zero {ν μ : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 1 < x) :
    olverQ ν μ x ≠ 0 := by
  rcases le_or_gt 0 μ with hμ | hμ
  · exact FerrersZeros.olverQ_ne_zero_of_nonneg hν hμ hx
  · have hs : (x : ℂ) - 1 ∈ slitPlane := by
      rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.mpr (by linarith)
    have h := olverQ_neg_order ν (-μ : ℝ) hs
    rw [show -((-μ : ℝ) : ℂ) = (μ : ℂ) by push_cast; ring] at h
    rw [h]
    exact FerrersZeros.olverQ_ne_zero_of_nonneg hν (by linarith) hx

/-- A `C²` function on `[a, b]` vanishing at both ends, whose second derivative is positive at
any positive critical point, is nonpositive on `[a, b]`. -/
theorem FerrersZeros.nonpos_of_ode {g g' g'' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hode : ∀ x ∈ Icc a b, 0 < g x → g' x = 0 → 0 < g'' x) (ha : g a = 0) (hb : g b = 0) :
    ∀ x ∈ Icc a b, g x ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hgy⟩ := hcon
  have hc : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hpos : 0 < g x0 := hgy.trans_le (hmax hy)
  have hxa : a < x0 :=
      lt_of_le_of_ne hx0.1 (fun h => by rw [← h, ha] at hpos; exact lt_irrefl _ hpos)
  have hxb : x0 < b := lt_of_le_of_ne hx0.2 (fun h => by rw [h, hb] at hpos; exact lt_irrefl _ hpos)
  have hloc : IsLocalMax g x0 := hmax.isLocalMax (Icc_mem_nhds hxa hxb)
  have hd0 : g' x0 = 0 := hloc.hasDerivAt_eq_zero (hg x0 hx0)
  have hdd := hode x0 hx0 hpos hd0
  -- `g'` is positive just to the right of `x0`
  have hsl := hasDerivAt_iff_tendsto_slope.mp (hg' x0 hx0)
  have hev : ∀ᶠ x in 𝓝[>] x0, 0 < g' x := by
    have h1 : ∀ᶠ x in 𝓝[≠] x0, 0 < slope g' x0 x := hsl.eventually (lt_mem_nhds hdd)
    filter_upwards [nhdsWithin_mono _ (fun x (hx : x ∈ Ioi x0) => ne_of_gt hx) h1,
      self_mem_nhdsWithin] with x hx hx'
    rw [slope_def_field, hd0, sub_zero] at hx
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hx')).mp hx
  obtain ⟨c, hc0, hcsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  set x := min ((x0 + c) / 2) ((x0 + b) / 2)
  have hx1 : x0 < x := lt_min (by linarith [hc0.out]) (by linarith)
  have hx2 : x < c := (min_le_left _ _).trans_lt (by linarith [hc0.out])
  have hx3 : x < b := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g g' hx1
    (fun t ht => (hg t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
    (fun t ht => hg t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hgξ : 0 < g' ξ := hcsub ⟨hξ.1, hξ.2.trans hx2⟩
  rw [hξeq] at hgξ
  have : g x0 < g x := by
    have := (div_pos_iff_of_pos_right (sub_pos.mpr hx1)).mp hgξ; linarith
  exact absurd (hmax ⟨by linarith, hx3.le⟩) (not_le.mpr this)

/-- Every real `x > 1` lies in the domain `{z | z - 1 ∈ slitPlane}`. -/
theorem FerrersZeros.one_lt_mem {x : ℝ} (hx : 1 < x) : (x : ℂ) ∈ {z : ℂ | z - 1 ∈ slitPlane} := by
  show (x : ℂ) - 1 ∈ slitPlane
  rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring]
  exact ofReal_mem_slitPlane.mpr (by linarith)

/-- The real ODE of `x ↦ Re 𝑸(x)` on `(1, ∞)`. -/
theorem FerrersZeros.real_ode (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    let Q := olverQ ν μ
    HasDerivAt (fun t : ℝ => (Q t).re) (deriv Q x).re x ∧
      HasDerivAt (fun t : ℝ => (deriv Q t).re) (deriv (deriv Q) x).re x ∧
      (1 - x ^ 2) * (deriv (deriv Q) x).re - 2 * x * (deriv Q x).re +
        (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * (Q x).re = 0 := by
  intro Q
  have hA := olverQ_analytic ν μ (x : ℂ) (FerrersZeros.one_lt_mem hx)
  refine ⟨hA.differentiableAt.hasDerivAt.real_of_complex,
    hA.deriv.differentiableAt.hasDerivAt.real_of_complex, ?_⟩
  have h := olverQ_ode ν μ (z := (x : ℂ)) (FerrersZeros.one_lt_mem hx)
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  have h' := congrArg re h
  rw [show (1 - (x : ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring,
    show ((ν : ℂ) * (ν + 1) - (μ : ℂ) ^ 2 / ((1 - x ^ 2 : ℝ) : ℂ)) =
      ((ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2) : ℝ) : ℂ) by push_cast; ring] at h'
  simpa only [add_re, sub_re, re_ofReal_mul, zero_re] using h'

/-- At most one exterior zero; the identically zero regularized solution is excluded. -/
theorem olverQ_at_most_one_exterior_zero {ν μ : ℝ} (hν : ν < -1)
    (hnondeg : ∃ x : ℝ, 1 < x ∧ olverQ ν μ x ≠ 0) :
    ∀ x y : ℝ, 1 < x → 1 < y → olverQ ν μ x=0 → olverQ ν μ y=0 → x=y := by
  set Q := olverQ ν μ
  have hνν : 0 < ν * (ν + 1) := by nlinarith
  -- two zeros `a < b` force `Q = 0` on `[a, b]`
  have key : ∀ a b : ℝ, 1 < a → a < b → Q a = 0 → Q b = 0 → ∀ t ∈ Icc a b, Q t = 0 := by
    intro a b ha hab hQa hQb t ht
    have hI : ∀ s ∈ Icc a b, 1 < s := fun s hs => ha.trans_le hs.1
    have hode : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → ∀ s ∈ Icc a b, 0 < σ * (Q s).re →
        σ * (deriv Q s).re = 0 → 0 < σ * (deriv (deriv Q) s).re := by
      intro σ hσ s hs hpos hd
      obtain ⟨-, -, he⟩ := FerrersZeros.real_ode ν μ (hI s hs)
      have hs1 : 1 - s ^ 2 < 0 := by nlinarith [hI s hs]
      have hq : 0 < ν * (ν + 1) - μ ^ 2 / (1 - s ^ 2) := by
        have : μ ^ 2 / (1 - s ^ 2) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hs1.le
        linarith
      have he' : (1 - s ^ 2) * (σ * (deriv (deriv Q) s).re) =
          2 * s * (σ * (deriv Q s).re) - (ν * (ν + 1) - μ ^ 2 / (1 - s ^ 2)) * (σ * (Q s).re) := by
        linear_combination σ * he
      rw [hd, mul_zero, zero_sub] at he'
      have : (1 - s ^ 2) * (σ * (deriv (deriv Q) s).re) < 0 := by
        rw [he']; exact neg_neg_of_pos (mul_pos hq hpos)
      by_contra hle
      push Not at hle
      nlinarith
    have hσ : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * (Q t).re ≤ 0 := by
      intro σ hσs
      refine FerrersZeros.nonpos_of_ode (g := fun s => σ * (Q s).re)
          (g' := fun s => σ * (deriv Q s).re)
        (g'' := fun s => σ * (deriv (deriv Q) s).re) hab
        (fun s hs => (FerrersZeros.real_ode ν μ (hI s hs)).1.const_mul σ)
        (fun s hs => (FerrersZeros.real_ode ν μ (hI s hs)).2.1.const_mul σ)
        (hode σ hσs) (by simp [hQa]) (by simp [hQb]) t ht
    have h1 := hσ 1 (Or.inl rfl)
    have h2 := hσ (-1) (Or.inr rfl)
    have hre : (Q t).re = 0 := by linarith
    have him : (Q t).im = 0 := olverQ_real ν μ (hI t ht)
    exact Complex.ext hre him
  intro x y hx hy hQx hQy
  by_contra hxy
  wlog hlt : x < y generalizing x y
  · exact this y x hy hx hQy hQx (Ne.symm hxy) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy))
  obtain ⟨w, hw, hQw⟩ := hnondeg
  -- identity theorem on the slit domain
  set U := {z : ℂ | z - 1 ∈ slitPlane}
  have hU : IsPreconnected U := Complex.isPreconnected_setOf_sub_one_mem_slitPlane
  have hfreq : ∃ᶠ z in 𝓝[≠] (x : ℂ), Q z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((x + (y - x) / (n + 2) : ℝ) : ℂ)) atTop (𝓝[≠] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ => x + (y - x) / ((n : ℝ) + 2)) atTop (𝓝 (x + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at this
        exact (continuous_ofReal.tendsto _).comp this
      · simp only [mem_compl_iff, mem_singleton_iff, ofReal_inj]
        have : 0 < (y - x) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
    refine ht.frequently (Frequently.of_forall fun n => ?_)
    have hn : (y - x) / ((n : ℝ) + 2) ≤ y - x := div_le_self (by linarith) (by linarith)
    have hn0 : 0 < (y - x) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    exact key x y hx hlt hQx hQy _ ⟨by linarith, by linarith⟩
  have hzero := (olverQ_analytic ν μ).eqOn_zero_of_preconnected_of_frequently_eq_zero hU
    (FerrersZeros.one_lt_mem hx) hfreq
  exact hQw (hzero (FerrersZeros.one_lt_mem hw))

end DLMF.Legendre
end
