/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.Contour.Residue.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Segment.Bounds
import TauCeti.Analysis.Green.Polygonal.Geometry
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Divisor counts for doubly periodic meromorphic functions

Temme, *Special Functions* (1996), §12.3 and Exercises 12.4–12.5. A `PeriodPair` consists of full
periods. Counts use meromorphic orders and include multiplicities.

The residue sum follows the contour argument in TauCeti's
`PeriodPair.integral_parallelogramPolygon_eq_finsum_residue`.
-/

@[expose] public noncomputable section
open Set Complex Filter Topology TauCeti.Contour
open scoped Real ComplexConjugate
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

private def cellCoordinates (L : PeriodPair) (a : ℂ) : ℂ ≃ₜ (Fin 2 → ℝ) :=
  (Homeomorph.subRight a).trans L.basis.equivFunL.toHomeomorph

private theorem cellCoordinates_apply (L : PeriodPair) (a z : ℂ) (i : Fin 2) :
    cellCoordinates L a z i = L.basis.repr (z - a) i := by
  simp [cellCoordinates]

private theorem openPeriodCell_eq_preimage (L : PeriodPair) (a : ℂ) :
    L.openPeriodCell a = cellCoordinates L a ⁻¹' univ.pi fun _ => Ioo 0 1 := by
  ext z
  simp [mem_openPeriodCell_iff, cellCoordinates_apply]

private theorem isOpen_openPeriodCell (L : PeriodPair) (a : ℂ) :
    IsOpen (L.openPeriodCell a) := by
  rw [openPeriodCell_eq_preimage]
  exact (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).preimage
    (cellCoordinates L a).continuous

private theorem mem_closure_openPeriodCell_iff (L : PeriodPair) (a z : ℂ) :
    z ∈ closure (L.openPeriodCell a) ↔ ∀ i, L.basis.repr (z - a) i ∈ Icc (0 : ℝ) 1 := by
  rw [openPeriodCell_eq_preimage, ← Homeomorph.preimage_closure, closure_pi_set]
  simp only [closure_Ioo zero_ne_one, mem_preimage, mem_univ_pi, cellCoordinates_apply]

private theorem starConvex_closure_openPeriodCell (L : PeriodPair) (a : ℂ) :
    StarConvex ℝ a (closure (L.openPeriodCell a)) := by
  intro z hz s t hs ht hst
  rw [mem_closure_openPeriodCell_iff] at hz ⊢
  intro i
  have heq : s • a + t • z - a = t • (z - a) := by
    rw [show s = 1 - t by linarith]
    module
  rw [heq, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨mul_nonneg ht (hz i).1, (mul_le_of_le_one_left (hz i).1 (by linarith)).trans (hz i).2⟩

private def periodCellPolygon (L : PeriodPair) (a : ℂ) : Polygon ℂ 4 :=
  ⟨![a, a + L.ω₁, a + L.ω₁ + L.ω₂, a + L.ω₂]⟩

private theorem periodCellPolygon_zero (L : PeriodPair) (a : ℂ) :
    periodCellPolygon L a 0 = a := rfl
private theorem periodCellPolygon_one (L : PeriodPair) (a : ℂ) :
    periodCellPolygon L a 1 = a + L.ω₁ := rfl
private theorem periodCellPolygon_two (L : PeriodPair) (a : ℂ) :
    periodCellPolygon L a 2 = a + L.ω₁ + L.ω₂ := rfl
private theorem periodCellPolygon_three (L : PeriodPair) (a : ℂ) :
    periodCellPolygon L a 3 = a + L.ω₂ := rfl

private theorem repr_add_periods (L : PeriodPair) (s t : ℝ) (i : Fin 2) :
    L.basis.repr (s • L.ω₁ + t • L.ω₂) i = ![s, t] i := by
  have h₁ : L.ω₁ = L.basis 0 := (L.basis_zero).symm
  have h₂ : L.ω₂ = L.basis 1 := (L.basis_one).symm
  rw [h₁, h₂]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self]
  fin_cases i <;> simp

private theorem add_smul_mem_frontier_openPeriodCell (L : PeriodPair) (a : ℂ)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hnot : ¬ (s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1)) :
    a + ((s : ℂ) * L.ω₁ + t * L.ω₂) ∈ frontier (L.openPeriodCell a) := by
  rw [frontier, (isOpen_openPeriodCell L a).interior_eq, Set.mem_sdiff,
    mem_closure_openPeriodCell_iff, mem_openPeriodCell_iff, add_sub_cancel_left,
    ← real_smul, ← real_smul]
  simp only [repr_add_periods, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨hs, ht⟩, hnot⟩

private theorem boundary_cellPolygon_subset_frontier (L : PeriodPair) (a : ℂ) :
    (periodCellPolygon L a).boundary ℝ ⊆ frontier (L.openPeriodCell a) := by
  intro z hz
  rw [Polygon.mem_boundary_iff] at hz
  obtain ⟨i, t, ht, rfl⟩ := hz
  rw [Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]
  have hrev : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  match i with
  | 0 =>
    convert add_smul_mem_frontier_openPeriodCell L a ht (show (0 : ℝ) ∈ Icc 0 1 by simp)
      (by simp) using 1
    simp [real_smul, periodCellPolygon_zero, periodCellPolygon_one]
  | 1 =>
    convert add_smul_mem_frontier_openPeriodCell L a (show (1 : ℝ) ∈ Icc 0 1 by simp) ht
      (by simp) using 1
    simp [real_smul, periodCellPolygon_one, periodCellPolygon_two, add_assoc]
  | 2 =>
    convert add_smul_mem_frontier_openPeriodCell L a hrev (show (1 : ℝ) ∈ Icc 0 1 by simp)
      (by simp) using 1
    simp [real_smul, periodCellPolygon_two, periodCellPolygon_three]
    ring
  | 3 =>
    convert add_smul_mem_frontier_openPeriodCell L a (show (0 : ℝ) ∈ Icc 0 1 by simp) hrev
      (by simp) using 1
    simp [real_smul, periodCellPolygon_three, periodCellPolygon_zero]
    ring

private theorem triangleDet_cellPolygon_eq (L : PeriodPair) {a z : ℂ}
    (hz : z ∈ L.openPeriodCell a) (i : Fin 4) :
    ∃ c : ℝ, 0 < c ∧
      TauCeti.Green.triangleDet (periodCellPolygon L a i)
        (periodCellPolygon L a (finRotate 4 i)) z = c * (conj L.ω₁ * L.ω₂).im := by
  set x := L.basis.repr (z - a) 0
  set y := L.basis.repr (z - a) 1
  have hx : x ∈ Ioo (0 : ℝ) 1 := hz 0
  have hy : y ∈ Ioo (0 : ℝ) 1 := hz 1
  have hz' : z = a + ((x : ℂ) * L.ω₁ + y * L.ω₂) := by
    have h := L.basis.sum_repr (z - a)
    rw [Fin.sum_univ_two, L.basis_zero, L.basis_one, real_smul, real_smul] at h
    change (x : ℂ) * L.ω₁ + y * L.ω₂ = z - a at h
    rw [h]
    ring
  rw [hz']
  match i with
  | 0 =>
    refine ⟨y, hy.1, ?_⟩
    simp [TauCeti.Green.triangleDet_def, periodCellPolygon_zero, periodCellPolygon_one]
    ring
  | 1 =>
    refine ⟨1 - x, sub_pos.2 hx.2, ?_⟩
    simp [TauCeti.Green.triangleDet_def, periodCellPolygon_one, periodCellPolygon_two]
    ring
  | 2 =>
    refine ⟨1 - y, sub_pos.2 hy.2, ?_⟩
    simp [TauCeti.Green.triangleDet_def, periodCellPolygon_two, periodCellPolygon_three]
    ring
  | 3 =>
    refine ⟨x, hx.1, ?_⟩
    simp [TauCeti.Green.triangleDet_def, periodCellPolygon_three, periodCellPolygon_zero]
    ring

private theorem im_conj_mul_periods_ne_zero (L : PeriodPair) :
    (conj L.ω₁ * L.ω₂).im ≠ 0 := by
  intro h
  have hratio : (L.ω₂ / L.ω₁).im = 0 := by
    rw [Complex.div_im, ← sub_div]
    simp only [mul_im, conj_re, conj_im] at h
    rw [show L.ω₂.im * L.ω₁.re - L.ω₂.re * L.ω₁.im = 0 by linarith, zero_div]
  let r := (L.ω₂ / L.ω₁).re
  have heq : (r : ℂ) = L.ω₂ / L.ω₁ := by
    apply Complex.ext
    · simp [r]
    · simp [hratio]
  have hw : L.ω₁ ≠ 0 := by
    simpa using L.indep.ne_zero (0 : Fin 2)
  have hp := (div_eq_iff hw).1 heq.symm
  have hdep : (-r) • L.ω₁ + (1 : ℝ) • L.ω₂ = 0 := by
    rw [real_smul, one_smul, Complex.ofReal_neg, neg_mul, hp]
    exact neg_add_cancel _
  exact one_ne_zero ((LinearIndependent.pair_iff.mp L.indep) (-r) 1 hdep).2

private theorem periodCellPolygon_trace_subset (L : PeriodPair) (a : ℂ) :
    Cycle.trace (periodCellPolygon L a).contourCycle ⊆ frontier (L.openPeriodCell a) := by
  rw [Polygon.trace_contourCycle]
  exact boundary_cellPolygon_subset_frontier L a

private theorem windingNumber_cellPolygon_eq (L : PeriodPair) {a z : ℂ}
    (hz : z ∈ L.openPeriodCell a) :
    Cycle.windingNumber z (periodCellPolygon L a).contourCycle =
      if 0 < (conj L.ω₁ * L.ω₂).im then 1 else -1 := by
  let P := periodCellPolygon L a
  have hoff : z ∉ P.boundary ℝ := by
    intro h
    exact (boundary_cellPolygon_subset_frontier L a h).2
      ((isOpen_openPeriodCell L a).interior_eq.symm ▸ hz)
  obtain ⟨m, hm⟩ := Cycle.exists_int_windingNumber_of_not_mem_trace P.contourCycle
    (by rwa [Polygon.trace_contourCycle])
  have hre : (m : ℝ) = ∑ i, (windingNumber (P.edgePath ℝ i) 0 1 z).re := by
    rw [← Complex.intCast_re, ← hm, P.windingNumber_contourCycle hoff, Complex.re_sum]
  have centered_edge (i : Fin 4) :
      P.edgePath ℝ i = fun t : ℝ => P i + t • (P (finRotate 4 i) - P i) := by
    ext1 t
    rw [Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]
  have hD := im_conj_mul_periods_ne_zero L
  by_cases h : 0 < (conj L.ω₁ * L.ω₂).im
  · have hedge (i : Fin 4) : (windingNumber (P.edgePath ℝ i) 0 1 z).re ∈ Ioo 0 (1 / 2) := by
      obtain ⟨c, hc, heq⟩ := triangleDet_cellPolygon_eq L hz i
      rw [centered_edge]
      exact windingNumber_segment_re_mem_Ioo
        (TauCeti.Green.im_div_sub_pos_of_triangleDet_pos (heq ▸ mul_pos hc h))
    rw [Fin.sum_univ_four] at hre
    have hmlo : (0 : ℤ) < m := by
      exact_mod_cast (show (0 : ℝ) < m by
        linarith [(hedge 0).1, (hedge 1).1, (hedge 2).1, (hedge 3).1])
    have hmhi : m < 2 := by
      exact_mod_cast (show (m : ℝ) < 2 by
        linarith [(hedge 0).2, (hedge 1).2, (hedge 2).2, (hedge 3).2])
    rw [hm, ite_eq_left h, show m = 1 by omega, Int.cast_one]
  · have hneg : (conj L.ω₁ * L.ω₂).im < 0 := lt_of_le_of_ne (le_of_not_gt h) hD
    have hedge (i : Fin 4) :
        (windingNumber (P.edgePath ℝ i) 0 1 z).re ∈ Ioo (-(1 / 2)) 0 := by
      obtain ⟨c, hc, heq⟩ := triangleDet_cellPolygon_eq L hz i
      let p := P i
      let q := P (finRotate 4 i)
      have hd : TauCeti.Green.triangleDet p q z < 0 := heq ▸ mul_neg_of_pos_of_neg hc hneg
      have hd' : 0 < TauCeti.Green.triangleDet q p z := by
        rw [TauCeti.Green.triangleDet_cyclic z q p, TauCeti.Green.triangleDet_swap,
          ← TauCeti.Green.triangleDet_cyclic z p q]
        exact neg_pos.mpr hd
      have hoff' : z ∉ segment ℝ p q := by
        rw [segment_eq_image']
        rintro ⟨t, ht, he⟩
        apply hoff
        rw [Polygon.mem_boundary_iff]
        refine ⟨i, t, ht, ?_⟩
        rw [centered_edge]
        exact he
      have hw := windingNumber_segment_re_mem_Ioo
        (TauCeti.Green.im_div_sub_pos_of_triangleDet_pos hd')
      rw [windingNumber_segment_swap hoff', Complex.neg_re] at hw
      rw [centered_edge]
      exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
    rw [Fin.sum_univ_four] at hre
    have hmlo : (-2 : ℤ) < m := by
      exact_mod_cast (show (-2 : ℝ) < m by
        linarith [(hedge 0).1, (hedge 1).1, (hedge 2).1, (hedge 3).1])
    have hmhi : m < 0 := by
      exact_mod_cast (show (m : ℝ) < 0 by
        linarith [(hedge 0).2, (hedge 1).2, (hedge 2).2, (hedge 3).2])
    rw [hm, ite_eq_right h, show m = -1 by omega, Int.cast_neg, Int.cast_one]

private theorem integral_cellPolygon_eq_zero (L : PeriodPair) {a : ℂ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f (frontier (L.openPeriodCell a)))
    (h₁ : Function.Periodic f L.ω₁) (h₂ : Function.Periodic f L.ω₂) :
    Cycle.integral f (periodCellPolygon L a).contourCycle = 0 := by
  -- Reverse the oppositely directed edges before translating them by a period.
  have hrev (v b : ℂ)
      (hb : ∀ t : ℝ, f (b + t * -v) = f (a + ((1 - t : ℝ) : ℂ) * v)) :
      ∫ t in (0 : ℝ)..1, f (b + t * -v) = ∫ t in (0 : ℝ)..1, f (a + t * v) := by
    simp_rw [hb]
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => f (a + t * v))]
    norm_num
  let P := periodCellPolygon L a
  change Cycle.integral f P.contourCycle = 0
  rw [P.integral_contourCycle (hcont.mono (boundary_cellPolygon_subset_frontier L a)),
    Fin.sum_univ_four]
  have d₀ : P (finRotate 4 0) - P 0 = L.ω₁ :=
    by simp [P, periodCellPolygon_zero, periodCellPolygon_one]
  have d₁ : P (finRotate 4 1) - P 1 = L.ω₂ :=
    by simp [P, periodCellPolygon_one, periodCellPolygon_two]
  have d₂ : P (finRotate 4 2) - P 2 = -L.ω₁ :=
    by simp [P, periodCellPolygon_two, periodCellPolygon_three]
  have d₃ : P (finRotate 4 3) - P 3 = -L.ω₂ :=
    by simp [P, periodCellPolygon_three, periodCellPolygon_zero]
  simp only [Polygon.edgePath, AffineMap.lineMap_apply_module', d₀, d₁, d₂, d₃]
  simp only [real_smul, P, periodCellPolygon_zero, periodCellPolygon_one,
    periodCellPolygon_two, periodCellPolygon_three]
  simp_rw [add_comm (_ * _) (a + L.ω₁ + L.ω₂), add_comm (_ * _) (a + _),
    add_comm (_ * _) a]
  have e₁ : ∫ t in (0 : ℝ)..1, f (a + L.ω₁ + t * L.ω₂) =
      ∫ t in (0 : ℝ)..1, f (a + t * L.ω₂) :=
    intervalIntegral.integral_congr fun t _ => by
      rw [show a + L.ω₁ + t * L.ω₂ = a + t * L.ω₂ + L.ω₁ by ring, h₁]
  have e₂ : ∫ t in (0 : ℝ)..1, f (a + L.ω₁ + L.ω₂ + t * -L.ω₁) =
      ∫ t in (0 : ℝ)..1, f (a + t * L.ω₁) := hrev _ _ fun t => by
    rw [show a + L.ω₁ + L.ω₂ + t * -L.ω₁ =
      a + ((1 - t : ℝ) : ℂ) * L.ω₁ + L.ω₂ by push_cast; ring, h₂]
  have e₃ : ∫ t in (0 : ℝ)..1, f (a + L.ω₂ + t * -L.ω₂) =
      ∫ t in (0 : ℝ)..1, f (a + t * L.ω₂) :=
    hrev _ _ fun t => by congr 1; push_cast; ring
  rw [e₁, e₂, e₃, neg_smul, neg_smul]
  abel

/-- The residue sum of an elliptic function in a fundamental parallelogram is zero,
Temme Exercise 12.4. -/
theorem finsum_residue_openPeriodCell_eq_zero (L : PeriodPair) (a : ℂ) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hper : ∀ w ∈ L.lattice, Function.Periodic f w)
    (hbd : ∀ z ∈ frontier (openPeriodCell L a), AnalyticAt ℂ f z) :
    (∑ᶠ z : ℂ, if z ∈ openPeriodCell L a then TauCeti.Contour.residue f z else 0) = 0 := by
  classical
  let cell := L.openPeriodCell a
  let C := (periodCellPolygon L a).contourCycle
  let R := (∑ j, ‖L.basis j‖) + 1
  let U := Metric.ball a R
  let K := Metric.closedBall a R
  have hKU : U ⊆ K := Metric.ball_subset_closedBall
  have hclU : closure cell ⊆ U := by
    have hcl := closure_minimal (L.openPeriodCell_subset_closedBall a) Metric.isClosed_closedBall
    exact hcl.trans (Metric.closedBall_subset_ball (lt_add_one _))
  have htrace : Cycle.trace C ⊆ frontier cell := periodCellPolygon_trace_subset L a
  have htraceCl : Cycle.trace C ⊆ closure cell := htrace.trans frontier_subset_closure
  have hnull := Cycle.isNullHomologous_of_starConvex (starConvex_closure_openPeriodCell L a)
    (Cycle.isIn_iff.2 htraceCl)
  have hfin : (K \ {z | AnalyticAt ℂ f z}).Finite :=
    (isCompact_closedBall a R).finite_sdiff_of_mem_codiscreteWithin
      (MeromorphicOn.eventually_codiscreteWithin_analyticAt f (fun w _ => hf w))
  let S := hfin.toFinset
  have hS {z : ℂ} : z ∈ S ↔ z ∈ K ∧ ¬ AnalyticAt ℂ f z := by simp [S]
  have hdiff : DifferentiableOn ℂ f (U \ (S : Set ℂ)) := by
    intro z hz
    have han : AnalyticAt ℂ f z := by
      by_contra hn
      exact hz.2 (hS.mpr ⟨hKU hz.1, hn⟩)
    exact han.differentiableAt.differentiableWithinAt
  have hoff (s : ℂ) (hs : s ∈ S) : s ∉ frontier cell :=
    fun h => (hS.mp hs).2 (hbd s h)
  -- Apply TauCeti’s cycle residue theorem on a ball containing the cell.
  have hres := Cycle.classicalResidueTheorem_nullHomologous Metric.isOpen_ball hdiff
    (fun s _ _ => hf s) (Cycle.isIn_iff.2 (htraceCl.trans hclU))
    (fun s hs h => hoff s hs (htrace h))
    (Cycle.isNullHomologous_iff.2 fun z hz =>
      Cycle.isNullHomologous_iff.1 hnull z (fun h => hz (hclU h)))
  have hint : Cycle.integral f C = 0 := integral_cellPolygon_eq_zero L
    (fun z hz => (hbd z hz).continuousAt.continuousWithinAt)
    (hper L.ω₁ L.ω₁_mem_lattice) (hper L.ω₂ L.ω₂_mem_lattice)
  rw [hint] at hres
  have hfactor : 2 * (π : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hsum : ∑ s ∈ S, Cycle.windingNumber s C * residue f s = 0 :=
    (mul_eq_zero.mp hres.symm).resolve_left hfactor
  let orientation : ℂ := if 0 < (conj L.ω₁ * L.ω₂).im then 1 else -1
  have heq : ∀ s ∈ S, Cycle.windingNumber s C * residue f s =
      orientation * (if s ∈ cell then residue f s else 0) := by
    intro s hs
    by_cases h : s ∈ cell
    · rw [ite_eq_left h, windingNumber_cellPolygon_eq L h]
    · have hnot : s ∉ closure cell := by
        intro hscl
        rw [closure_eq_self_union_frontier] at hscl
        exact hscl.elim h (hoff s hs)
      rw [ite_eq_right h, Cycle.isNullHomologous_iff.1 hnull s hnot, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl heq, ← Finset.mul_sum] at hsum
  have horientation : orientation ≠ 0 := by
    dsimp [orientation]
    split <;> norm_num
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · exact (mul_eq_zero.mp hsum).resolve_left horientation
  · intro z hz
    rw [Function.mem_support] at hz
    by_cases hc : z ∈ cell
    · exact hS.mpr ⟨hKU (hclU (subset_closure hc)), fun h =>
        hz (by rw [ite_eq_left hc, residue_eq_zero_of_analyticAt h])⟩
    · exact False.elim (hz (ite_eq_right hc))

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
