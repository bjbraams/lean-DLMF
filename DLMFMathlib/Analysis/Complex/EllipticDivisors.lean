/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.Contour.Residue.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Contour.Residue.LogDeriv
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Divisor counts for doubly periodic meromorphic functions

Temme, *Special Functions* (1996), §12.3 and Exercises 12.4–12.5. A `PeriodPair` consists of full
periods, rather than
half-periods. Counts use meromorphic orders and include multiplicities.
-/

@[expose] public noncomputable section
open Set Complex Filter Topology
attribute [local instance] Classical.propDecidable
namespace PeriodPair

/-- The open translated fundamental parallelogram for a pair of full periods,
Temme §12.3. -/
def openPeriodCell (L : PeriodPair) (a : ℂ) : Set ℂ :=
  {z | ∀ j : Fin 2, L.basis.repr (z - a) j ∈ Ioo (0 : ℝ) 1}

/-- The basis-coordinate definition of a fundamental period cell. -/
theorem mem_openPeriodCell_iff (L : PeriodPair) (a z : ℂ) :
    z ∈ openPeriodCell L a ↔ ∀ j : Fin 2, L.basis.repr (z - a) j ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- Pole multiplicity at a point, with zero for nonpoles,
Temme §12.3. -/
def poleMultiplicity (f : ℂ → ℂ) (z : ℂ) : ℕ :=
  Int.toNat (-((meromorphicOrderAt f z).untopD 0))

/-- Zero multiplicity at a point, with zero for poles and for an infinite order.
The infinite-order case is excluded in the nonconstant counting theorems.
Temme §12.3. -/
def zeroMultiplicity (f : ℂ → ℂ) (z : ℂ) : ℕ :=
  Int.toNat ((meromorphicOrderAt f z).untopD 0)

/-- The positive part of the negative meromorphic order. -/
theorem poleMultiplicity_def (f : ℂ → ℂ) (z : ℂ) :
    poleMultiplicity f z = Int.toNat (-((meromorphicOrderAt f z).untopD 0)) := rfl

/-- The positive part of the meromorphic order. -/
theorem zeroMultiplicity_def (f : ℂ → ℂ) (z : ℂ) :
    zeroMultiplicity f z = Int.toNat ((meromorphicOrderAt f z).untopD 0) := rfl

/-- The total pole multiplicity in an open period cell,
Temme Exercises 12.4–12.5. -/
def poleCount (L : PeriodPair) (a : ℂ) (f : ℂ → ℂ) : ℕ :=
  ∑ᶠ z : ℂ, if z ∈ openPeriodCell L a then poleMultiplicity f z else 0

/-- The total multiplicity of the preimages of a finite value in a period cell,
Temme Exercises 12.4–12.5. -/
def valueCount (L : PeriodPair) (a : ℂ) (f : ℂ → ℂ) (c : ℂ) : ℕ :=
  ∑ᶠ z : ℂ, if z ∈ openPeriodCell L a then zeroMultiplicity (fun w => f w - c) z else 0

/-- The finite-support sum defining the pole count. -/
theorem poleCount_def (L : PeriodPair) (a : ℂ) (f : ℂ → ℂ) :
    poleCount L a f = ∑ᶠ z : ℂ, if z ∈ openPeriodCell L a then poleMultiplicity f z else 0 := rfl

/-- The finite-support sum defining the value count. -/
theorem valueCount_def (L : PeriodPair) (a : ℂ) (f : ℂ → ℂ) (c : ℂ) :
    valueCount L a f c =
      ∑ᶠ z : ℂ, if z ∈ openPeriodCell L a then zeroMultiplicity (fun w => f w - c) z else 0 := rfl

/-- An open period cell is bounded: it lies in a closed ball about its corner. -/
theorem openPeriodCell_subset_closedBall (L : PeriodPair) (a : ℂ) :
    openPeriodCell L a ⊆ Metric.closedBall a (∑ j, ‖L.basis j‖) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  rw [← L.basis.sum_repr (z - a)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hj := hz j
  rw [norm_smul, Real.norm_of_nonneg hj.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hj.2.le

/-- Only finitely many poles occur in a fundamental period cell,
Temme Exercise 12.4. -/
theorem finite_poles_openPeriodCell (L : PeriodPair) (a : ℂ) {f : ℂ → ℂ}
    (hf : Meromorphic f) :
    {z | z ∈ openPeriodCell L a ∧ 0 < poleMultiplicity f z}.Finite := by
  set R := ∑ j, ‖L.basis j‖
  have hfin := (MeromorphicOn.divisor f (Metric.closedBall a R)).finiteSupport
    (isCompact_closedBall a R)
  refine hfin.subset fun z ⟨hz, hp⟩ => ?_
  have hzR := openPeriodCell_subset_closedBall L a hz
  rw [Function.mem_support, MeromorphicOn.divisor_apply (fun x _ => hf x) hzR]
  intro h0
  simp only [poleMultiplicity] at hp
  rw [show (meromorphicOrderAt f z).untopD 0 = (meromorphicOrderAt f z).untop₀ from rfl, h0] at hp
  simp at hp

/-- The residue sum of an elliptic function in a fundamental parallelogram is zero,
Temme Exercise 12.4. -/
theorem finsum_residue_openPeriodCell_eq_zero (L : PeriodPair) (a : ℂ) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hper : ∀ w ∈ L.lattice, Function.Periodic f w)
    (hbd : ∀ z ∈ frontier (openPeriodCell L a), AnalyticAt ℂ f z) :
    (∑ᶠ z : ℂ, if z ∈ openPeriodCell L a then TauCeti.Contour.residue f z else 0) = 0 := by
  sorry

/-- A vanishing pole multiplicity means a nonnegative meromorphic order. -/
theorem meromorphicOrderAt_nonneg_of_poleMultiplicity_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (h : poleMultiplicity f z = 0) : 0 ≤ meromorphicOrderAt f z := by
  rw [poleMultiplicity_def] at h
  cases ho : meromorphicOrderAt f z with
  | top => exact le_top
  | coe n =>
    rw [ho] at h
    simp only [WithTop.untopD_coe, Int.toNat_eq_zero, Left.neg_nonpos_iff] at h
    exact_mod_cast h

/-- A pole multiplicity one means meromorphic order `-1`. -/
theorem meromorphicOrderAt_eq_neg_one_of_poleMultiplicity_eq_one {f : ℂ → ℂ} {z : ℂ}
    (h : poleMultiplicity f z = 1) : meromorphicOrderAt f z = -1 := by
  rw [poleMultiplicity_def] at h
  cases ho : meromorphicOrderAt f z with
  | top => rw [ho] at h; simp at h
  | coe n =>
    rw [ho] at h
    simp only [WithTop.untopD_coe] at h
    have : n = -1 := by omega
    rw [this]
    rfl

/-- A function with nonnegative order agrees near the point, off the point, with an analytic
function. -/
theorem exists_analyticAt_eventuallyEq_of_meromorphicOrderAt_nonneg {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (h : 0 ≤ meromorphicOrderAt f z) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ f =ᶠ[nhdsWithin z {z}ᶜ] g :=
  ⟨_, (MeromorphicAt.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt hf).1 h,
    MeromorphicAt.eq_nhdsNE_toMeromorphicNFAt hf⟩

/-- Punctured limits of `f` agree near `z` with an analytic function that agrees with `f` on a
punctured neighbourhood of `z`. -/
theorem limUnder_nhdsNE_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (hfg : f =ᶠ[nhdsWithin z {z}ᶜ] g) :
    (fun w => limUnder (nhdsWithin w {w}ᶜ) f) =ᶠ[nhds z] g := by
  have hc : ∀ᶠ w in nhds z, ContinuousAt g w :=
    hg.eventually_analyticAt.mono fun w hw => hw.continuousAt
  have hfg' : ∀ᶠ w in nhds z, w ≠ z → f w = g w := eventually_nhdsWithin_iff.1 hfg
  filter_upwards [hc, hfg'.eventually_nhds] with w hcw hw
  apply Filter.Tendsto.limUnder_eq
  by_cases hwz : w = z
  · subst hwz
    exact (hcw.tendsto.mono_left nhdsWithin_le_nhds).congr' (hfg.mono fun y hy => hy.symm)
  · have he : f =ᶠ[nhds w] g := by
      filter_upwards [hw, eventually_ne_nhds hwz] with y hy hyz using hy hyz
    exact (hcw.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (nhdsWithin_le_nhds he.symm)

/-- Every point is congruent modulo the lattice to a point of the closed period cell. -/
theorem exists_sub_mem_closure_openPeriodCell (L : PeriodPair) (a z : ℂ) :
    ∃ ω ∈ L.lattice, z - ω ∈ closure (openPeriodCell L a) := by
  set c : Fin 2 → ℝ := fun j => L.basis.repr (z - a) j
  set ω : ℂ := (⌊c 0⌋ : ℝ) • L.basis 0 + (⌊c 1⌋ : ℝ) • L.basis 1
  have hω : ω ∈ L.lattice := mem_lattice.2 ⟨⌊c 0⌋, ⌊c 1⌋, by simp [ω, Complex.real_smul]⟩
  refine ⟨ω, hω, ?_⟩
  set v : ℂ := L.basis 0 + L.basis 1
  have hrepr : ∀ (t : ℝ) (j : Fin 2),
      L.basis.repr (z - ω + t • v - a) j = c j - ⌊c j⌋ + t := by
    intro t j
    rw [show z - ω + t • v - a = (z - a) - ω + t • v by ring]
    simp only [map_add, map_sub, map_smul, ω, v, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, c]
    fin_cases j <;> simp
  have hlim : Tendsto (fun t : ℝ => z - ω + t • v) (nhdsWithin 0 (Ioi 0)) (nhds (z - ω)) := by
    have : Continuous fun t : ℝ => z - ω + t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hj : ∀ j : Fin 2, ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), c j - ⌊c j⌋ + t ∈ Ioo (0 : ℝ) 1 := by
    intro j
    have h0 := Int.fract_nonneg (c j)
    have h1 := Int.fract_lt_one (c j)
    rw [Int.fract] at h0 h1
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - (c j - ⌊c j⌋) by linarith)] with t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [Filter.eventually_all.2 hj] with t ht j
  rw [hrepr]
  exact ht j

/-- A nonconstant doubly periodic meromorphic function has at least two poles,
counted with multiplicity, in a cell whose boundary contains no pole,
Temme Exercise 12.4. -/
theorem two_le_poleCount (L : PeriodPair) (a : ℂ) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hper : ∀ w ∈ L.lattice, Function.Periodic f w)
    (hnonconst : ∃ z w, AnalyticAt ℂ f z ∧ AnalyticAt ℂ f w ∧ f z ≠ f w)
    (hbd : ∀ z ∈ frontier (openPeriodCell L a), AnalyticAt ℂ f z) :
    2 ≤ poleCount L a f := by
  by_contra hlt
  push Not at hlt
  have hfin := finite_poles_openPeriodCell L a hf
  set S := hfin.toFinset
  have hsupp : (Function.support fun z : ℂ =>
      if z ∈ openPeriodCell L a then poleMultiplicity f z else 0) ⊆ S := by
    intro z hz
    rw [Function.mem_support] at hz
    split_ifs at hz with hc
    · exact hfin.mem_toFinset.2 ⟨hc, Nat.pos_of_ne_zero hz⟩
    · exact absurd rfl hz
  rw [poleCount_def, finsum_eq_sum_of_support_subset _ hsupp] at hlt
  by_cases hex : ∃ z₀ ∈ openPeriodCell L a, 0 < poleMultiplicity f z₀
  · obtain ⟨z₀, hz₀, hp₀⟩ := hex
    have hz₀S : z₀ ∈ S := hfin.mem_toFinset.2 ⟨hz₀, hp₀⟩
    rw [← Finset.add_sum_erase _ _ hz₀S] at hlt
    simp only [hz₀, ↓reduceIte] at hlt
    have hone : poleMultiplicity f z₀ = 1 := by omega
    have hrest : ∀ z ∈ openPeriodCell L a, z ≠ z₀ → poleMultiplicity f z = 0 := by
      intro z hz hne
      by_cases hzS : z ∈ S
      · have hle := Finset.single_le_sum (f := fun z : ℂ =>
          if z ∈ openPeriodCell L a then poleMultiplicity f z else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hne, hzS⟩)
        simp only [hz, ↓reduceIte] at hle
        omega
      · by_contra h0
        exact hzS (hfin.mem_toFinset.2 ⟨hz, Nat.pos_of_ne_zero h0⟩)
    have hord := meromorphicOrderAt_eq_neg_one_of_poleMultiplicity_eq_one hone
    have hres : TauCeti.Contour.residue f z₀ ≠ 0 := by
      rw [TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hord]
      exact (hf z₀).meromorphicTrailingCoeffAt_ne_zero (by rw [hord]; decide)
    apply hres
    rw [← finsum_residue_openPeriodCell_eq_zero L a hf hper hbd, finsum_eq_single _ z₀]
    · simp only [hz₀, ↓reduceIte]
    intro z hz
    split_ifs with hc
    · exact TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg
        (meromorphicOrderAt_nonneg_of_poleMultiplicity_eq_zero (hrest z hc hz))
    · rfl
  push Not at hex
  have hcl : ∀ y ∈ closure (openPeriodCell L a),
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g y ∧ f =ᶠ[nhdsWithin y {y}ᶜ] g := by
    intro y hy
    rw [closure_eq_self_union_frontier] at hy
    rcases hy with hy | hy
    · exact exists_analyticAt_eventuallyEq_of_meromorphicOrderAt_nonneg (hf y)
        (meromorphicOrderAt_nonneg_of_poleMultiplicity_eq_zero (Nat.le_zero.1 (hex y hy)))
    · exact ⟨f, hbd y hy, EventuallyEq.rfl⟩
  have hP : ∀ z, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ f =ᶠ[nhdsWithin z {z}ᶜ] g := by
    intro z
    obtain ⟨ω, hω, hy⟩ := exists_sub_mem_closure_openPeriodCell L a z
    obtain ⟨g, hg, hfg⟩ := hcl _ hy
    refine ⟨fun w => g (w - ω), hg.comp_of_eq (analyticAt_id.sub analyticAt_const) rfl, ?_⟩
    have ht : Tendsto (fun w => w - ω) (nhdsWithin z {z}ᶜ) (nhdsWithin (z - ω) {z - ω}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_sub_right ω).tendsto z |>.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simpa [sub_left_inj] using hw
    filter_upwards [hfg.comp_tendsto ht] with w hw
    simp only [Function.comp] at hw
    rw [← hw]
    exact ((hper ω hω).sub_eq w).symm
  set G : ℂ → ℂ := fun w => limUnder (nhdsWithin w {w}ᶜ) f
  have hG : ∀ z, AnalyticAt ℂ G z ∧ Tendsto f (nhdsWithin z {z}ᶜ) (nhds (G z)) := by
    intro z
    obtain ⟨g, hg, hfg⟩ := hP z
    have he := limUnder_nhdsNE_eventuallyEq hg hfg
    refine ⟨hg.congr he.symm, ?_⟩
    have he0 : G z = g z := he.eq_of_nhds
    rw [he0]
    exact (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hfg.mono fun y hy => hy.symm)
  have hGper : ∀ ω ∈ L.lattice, ∀ z, G (z + ω) = G z := by
    intro ω hω z
    have ht : Tendsto (fun w => w + ω) (nhdsWithin z {z}ᶜ) (nhdsWithin (z + ω) {z + ω}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.add continuous_const).tendsto z |>.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simpa [add_left_inj] using hw
    have h1 := (hG (z + ω)).2.comp ht
    have hfun : f ∘ (fun w => w + ω) = f := funext fun w => hper ω hω w
    rw [hfun] at h1
    exact tendsto_nhds_unique h1 (hG z).2
  have hGd : Differentiable ℂ G := fun z => (hG z).1.differentiableAt
  have hK : IsCompact (closure (openPeriodCell L a)) :=
    (Metric.isBounded_closedBall.subset (openPeriodCell_subset_closedBall L a)).isCompact_closure
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hGd.continuous.continuousOn
  have hbdd : Bornology.IsBounded (range G) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨ω, hω, hy⟩ := exists_sub_mem_closure_openPeriodCell L a z
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_add_cancel z ω, hGper ω hω]
    exact hM _ hy
  obtain ⟨z, w, hz, hw, hne⟩ := hnonconst
  have hfz : G z = f z := (limUnder_nhdsNE_eventuallyEq hz EventuallyEq.rfl).eq_of_nhds
  have hfw : G w = f w := (limUnder_nhdsNE_eventuallyEq hw EventuallyEq.rfl).eq_of_nhds
  exact hne (hfz ▸ hfw ▸ hGd.apply_eq_apply_of_bounded hbdd z w)

/-- A nonnegative meromorphic order gives no pole. -/
theorem poleMultiplicity_eq_zero_of_nonneg {f : ℂ → ℂ} {z : ℂ}
    (h : 0 ≤ meromorphicOrderAt f z) : poleMultiplicity f z = 0 := by
  rw [poleMultiplicity_def]
  cases ho : meromorphicOrderAt f z with
  | top => simp
  | coe n =>
    rw [ho] at h
    have : 0 ≤ n := by exact_mod_cast h
    simp only [WithTop.untopD_coe]
    omega

/-- Subtracting a constant does not change pole multiplicities. -/
theorem poleMultiplicity_sub_const {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) (c : ℂ) :
    poleMultiplicity (fun w => f w - c) z = poleMultiplicity f z := by
  have hc : MeromorphicAt (fun _ : ℂ => -c) z := MeromorphicAt.const _ _
  have hc0 : 0 ≤ meromorphicOrderAt (fun _ : ℂ => -c) z :=
    analyticAt_const.meromorphicOrderAt_nonneg
  have he : (fun w => f w - c) = f + fun _ => -c := by
    funext w
    simp [sub_eq_add_neg]
  by_cases ho : meromorphicOrderAt f z < 0
  · rw [poleMultiplicity_def, poleMultiplicity_def, he,
      meromorphicOrderAt_add_eq_left_of_lt hc (ho.trans_le hc0)]
  · push Not at ho
    rw [poleMultiplicity_eq_zero_of_nonneg ho, poleMultiplicity_eq_zero_of_nonneg]
    rw [he]
    exact le_trans (le_min ho hc0) (meromorphicOrderAt_add hf hc)

/-- A finite meromorphic order is the zero multiplicity minus the pole multiplicity. -/
theorem zeroMultiplicity_sub_poleMultiplicity {f : ℂ → ℂ} {z : ℂ} {n : ℤ}
    (h : meromorphicOrderAt f z = n) :
    (zeroMultiplicity f z : ℤ) - poleMultiplicity f z = n := by
  rw [zeroMultiplicity_def, poleMultiplicity_def, h]
  simp only [WithTop.untopD_coe]
  omega

/-- Every value has as many preimages as there are poles, including multiplicities,
Temme Exercise 12.5. -/
theorem valueCount_eq_poleCount (L : PeriodPair) (a : ℂ) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hper : ∀ w ∈ L.lattice, Function.Periodic f w)
    (hnonconst : ∃ z w, AnalyticAt ℂ f z ∧ AnalyticAt ℂ f w ∧ f z ≠ f w)
    (c : ℂ) (hbd : ∀ z ∈ frontier (openPeriodCell L a),
      meromorphicOrderAt (fun w => f w - c) z = 0) :
    {z | z ∈ openPeriodCell L a ∧ 0 < zeroMultiplicity (fun w => f w - c) z}.Finite ∧
      valueCount L a f c = poleCount L a f := by
  set g : ℂ → ℂ := fun w => f w - c
  have hg : Meromorphic g := fun x => (hf x).sub (MeromorphicAt.const _ _)
  have hgtop : ∀ u, meromorphicOrderAt g u ≠ ⊤ := by
    refine (Meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall hg).1 ?_
    obtain ⟨z₁, w₁, hz₁, hw₁, hne⟩ := hnonconst
    have hex : ∃ p, AnalyticAt ℂ f p ∧ f p ≠ c := by
      by_contra h
      push Not at h
      exact hne ((h z₁ hz₁).trans (h w₁ hw₁).symm)
    obtain ⟨p, hp, hpc⟩ := hex
    refine ⟨p, fun htop => hpc ?_⟩
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have h1 : Tendsto g (𝓝[≠] p) (𝓝 (g p)) :=
      (hp.sub analyticAt_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto g (𝓝[≠] p) (𝓝 0) := tendsto_const_nhds.congr' (htop.mono fun y hy => hy.symm)
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h0)
  have hZfin : {z | z ∈ openPeriodCell L a ∧ 0 < zeroMultiplicity g z}.Finite := by
    set R := ∑ j, ‖L.basis j‖
    have hfin := (MeromorphicOn.divisor g (Metric.closedBall a R)).finiteSupport
      (isCompact_closedBall a R)
    refine hfin.subset fun z ⟨hz, hp⟩ => ?_
    have hzR := openPeriodCell_subset_closedBall L a hz
    rw [Function.mem_support, MeromorphicOn.divisor_apply (fun x _ => hg x) hzR]
    intro h0
    simp only [zeroMultiplicity] at hp
    rw [show (meromorphicOrderAt g z).untopD 0 = (meromorphicOrderAt g z).untop₀ from rfl, h0]
      at hp
    simp at hp
  refine ⟨hZfin, ?_⟩
  set φ : ℂ → ℂ := logDeriv g
  have hφ : ∀ z, MeromorphicAt φ z := fun z => (hg z).logDeriv
  set ψ : ℂ → ℂ := fun w => limUnder (𝓝[≠] w) φ
  have hψφ : ∀ z, ψ =ᶠ[𝓝[≠] z] φ := by
    intro z
    filter_upwards [(hφ z).eventually_analyticAt] with y hy
    exact (hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hψ : Meromorphic ψ := fun z => (hφ z).congr (hψφ z).symm
  have hφper : ∀ ω ∈ L.lattice, Function.Periodic φ ω := by
    intro ω hω y
    have hgper : (fun x => g (x + ω)) = g := funext fun x => by simp only [g, hper ω hω x]
    simp only [φ, logDeriv_apply]
    rw [← deriv_comp_add_const, hgper, show g (y + ω) = g y by simp only [g, hper ω hω y]]
  have hψper : ∀ ω ∈ L.lattice, Function.Periodic ψ ω := by
    intro ω hω y
    have hmap := Homeomorph.map_punctured_nhds_eq (Homeomorph.addRight ω) y
    simp only [Homeomorph.coe_addRight] at hmap
    have hcomp : φ ∘ (fun x => x + ω) = φ := funext fun x => hφper ω hω x
    simp only [ψ]
    rw [← hmap, limUnder, limUnder, Filter.map_map, hcomp]
  have hψbd : ∀ z ∈ frontier (openPeriodCell L a), AnalyticAt ℂ ψ z := by
    intro z hz
    have h0 := hbd z hz
    set h := toMeromorphicNFAt g z
    have hh : AnalyticAt ℂ h z :=
      (MeromorphicAt.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt (hg z)).1
        h0.symm.le
    have hhz : h z ≠ 0 :=
      (MeromorphicAt.meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero (hg z)).1 h0
    have hgh : g =ᶠ[𝓝[≠] z] h := MeromorphicAt.eq_nhdsNE_toMeromorphicNFAt (hg z)
    have hl : AnalyticAt ℂ (logDeriv h) z := by
      have := hh.deriv.div hh hhz
      exact this.congr (Eventually.of_forall fun y => by simp [logDeriv_apply])
    have hφh : φ =ᶠ[𝓝[≠] z] logDeriv h := by
      have hgh' : ∀ᶠ w in 𝓝 z, w ≠ z → g w = h w := eventually_nhdsWithin_iff.1 hgh
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hgh'.eventually_nhds,
        self_mem_nhdsWithin] with y hy hyz
      have he : g =ᶠ[𝓝 y] h := by
        filter_upwards [hy, eventually_ne_nhds hyz] with w hw hwz using hw hwz
      simp only [φ, logDeriv_apply, he.deriv_eq, he.eq_of_nhds]
    exact hl.congr (limUnder_nhdsNE_eventuallyEq hl hφh).symm
  have hsum0 := finsum_residue_openPeriodCell_eq_zero L a hψ hψper hψbd
  have hres : ∀ z, TauCeti.Contour.residue ψ z =
      ((zeroMultiplicity g z : ℂ) - (poleMultiplicity f z : ℂ)) := by
    intro z
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (hgtop z)
    rw [TauCeti.Contour.residue_congr_nhdsNE (hψφ z),
      TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt (hg z) hn.symm,
      ← poleMultiplicity_sub_const (hf z) c, ← zeroMultiplicity_sub_poleMultiplicity hn.symm]
    push_cast
    rfl
  have hPfin := finite_poles_openPeriodCell L a hf
  set T := hZfin.toFinset ∪ hPfin.toFinset
  have hzT : ∀ z ∈ openPeriodCell L a, z ∉ T →
      zeroMultiplicity g z = 0 ∧ poleMultiplicity f z = 0 := by
    intro z hz hT
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, mem_ofPred_eq, not_or] at hT
    exact ⟨Nat.eq_zero_of_not_pos fun h => hT.1 ⟨hz, h⟩,
      Nat.eq_zero_of_not_pos fun h => hT.2 ⟨hz, h⟩⟩
  have hV : (valueCount L a f c : ℂ) =
      ∑ z ∈ T, ((if z ∈ openPeriodCell L a then zeroMultiplicity g z else 0 : ℕ) : ℂ) := by
    rw [valueCount_def, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · push_cast
      rfl
    · intro z hz
      rw [Function.mem_support] at hz
      split_ifs at hz with hc
      · by_contra hT
        rw [Finset.mem_coe] at hT
        exact hz (hzT z hc hT).1
      · exact absurd rfl hz
  have hP : (poleCount L a f : ℂ) =
      ∑ z ∈ T, ((if z ∈ openPeriodCell L a then poleMultiplicity f z else 0 : ℕ) : ℂ) := by
    rw [poleCount_def, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · push_cast
      rfl
    · intro z hz
      rw [Function.mem_support] at hz
      split_ifs at hz with hc
      · by_contra hT
        rw [Finset.mem_coe] at hT
        exact hz (hzT z hc hT).2
      · exact absurd rfl hz
  have hR : (∑ᶠ z : ℂ, if z ∈ openPeriodCell L a then TauCeti.Contour.residue ψ z else 0) =
      ∑ z ∈ T, (((if z ∈ openPeriodCell L a then zeroMultiplicity g z else 0 : ℕ) : ℂ) -
        ((if z ∈ openPeriodCell L a then poleMultiplicity f z else 0 : ℕ) : ℂ)) := by
    rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp [hres]
    · intro z hz
      rw [Function.mem_support] at hz
      split_ifs at hz with hc
      · by_contra hT
        rw [Finset.mem_coe] at hT
        obtain ⟨h1, h2⟩ := hzT z hc hT
        exact hz (by rw [hres, h1, h2]; simp)
      · exact absurd rfl hz
  rw [hR, Finset.sum_sub_distrib, ← hV, ← hP, sub_eq_zero] at hsum0
  exact_mod_cast hsum0

end PeriodPair
