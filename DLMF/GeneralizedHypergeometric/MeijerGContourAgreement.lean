/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG
public import TauCeti.Analysis.Contour.Cycle.Winding

import DLMF.Gamma.VerticalBounds
import DLMF.GeneralizedHypergeometric.MeijerGContourClosure
import DLMF.GeneralizedHypergeometric.MeijerGIntegrability
import DLMF.GeneralizedHypergeometric.MeijerGKernelBounds
import DLMFMathlib.Analysis.Complex.BarnesResidue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy

/-!
# Agreement of Meijer G contour integrals

Finite truncations are closed on a common vertical line. Their winding certificates
give identical indices around the kernel poles, so homological Cauchy's theorem
identifies the closed integrals. The affine tails and the Gamma estimates give the
limits of the corresponding open integrals.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Contour
open scoped Real Topology

namespace DLMF.Hypergeometric

open MeijerGContour

/-- The complement of the numerator Gamma poles of the kernel. -/
@[expose]
def MeijerGParameters.poleDomain (P : MeijerGParameters) : Set ℂ :=
  {z | (∀ b ∈ P.b.take P.m, ∀ k : ℕ, z ≠ b + k) ∧
    (∀ a ∈ P.a.take P.n, ∀ k : ℕ, z ≠ a - 1 - k)}

open MeijerGParameters

/-- An upper numerator pole `a-1-k` is excluded from the kernel domain. -/
private theorem upper_pole_notMem (P : MeijerGParameters) {a : ℂ}
    (ha : a ∈ P.a.take P.n) (k : ℕ) : a - 1 - k ∉ poleDomain P :=
  fun hz => hz.2 a ha k rfl

/-- A lower numerator pole `b+k` is excluded from the kernel domain. -/
private theorem lower_pole_notMem (P : MeijerGParameters) {b : ℂ}
    (hb : b ∈ P.b.take P.m) (k : ℕ) : b + k ∉ poleDomain P :=
  fun hz => hz.1 b hb k rfl

/-- A point outside the pole complement is a numerator Gamma pole from one of the two families. -/
theorem MeijerGParameters.notMem_poleDomain {P : MeijerGParameters} {z : ℂ}
    (hz : z ∉ poleDomain P) :
    (∃ b ∈ P.b.take P.m, ∃ k : ℕ, z = b + k) ∨
      (∃ a ∈ P.a.take P.n, ∃ k : ℕ, z = a - 1 - k) := by
  classical
  by_contra h
  obtain ⟨hb, ha⟩ := not_or.mp h
  exact hz ⟨fun b hb' k he => hb ⟨b, hb', k, he⟩, fun a ha' k he => ha ⟨a, ha', k, he⟩⟩

/-- The kernel's pole complement is open. -/
theorem MeijerGParameters.isOpen_poleDomain (P : MeijerGParameters) : IsOpen (poleDomain P) := by
  have ha (a : ℂ) : IsOpen {z : ℂ | ∀ k : ℕ, z ≠ a - 1 - k} :=
    BarnesResidue.isOpen_ne_sub_nat (a - 1)
  have hb (b : ℂ) : IsOpen {z : ℂ | ∀ k : ℕ, z ≠ b + k} := by
    convert (BarnesResidue.isOpen_ne_sub_nat (-b)).preimage continuous_neg using 1
    ext z
    constructor <;> intro H k h
    · exact H k (by linear_combination -h)
    · exact H k (by linear_combination -h)
  convert (((P.b.take P.m).finite_toSet.isOpen_biInter fun b _ => hb b).inter
    ((P.a.take P.n).finite_toSet.isOpen_biInter fun a _ => ha a)) using 1
  ext z
  simp [poleDomain]

/-- A finite list product of complex differentiable factors is differentiable at their common
point. -/
private theorem differentiableAt_list_prod {z : ℂ} {ι : Type*} (L : List ι) (G : ι → ℂ → ℂ)
    (hG : ∀ i ∈ L, DifferentiableAt ℂ (G i) z) :
    DifferentiableAt ℂ (fun w => (L.map fun i => G i w).prod) z := by
  induction L with
  | nil => simpa only [List.map_nil, List.prod_nil] using differentiableAt_const (c := (1 : ℂ))
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hG i List.mem_cons_self).mul (ih fun j hj => hG j (List.mem_cons_of_mem _ hj))

/-- The kernel is holomorphic off its numerator Gamma poles. -/
theorem differentiableOn_meijerGKernelLog (P : MeijerGParameters) (w : ℂ) :
    DifferentiableOn ℂ (meijerGKernelLog P w) (poleDomain P) := by
  intro z hz
  have hB := differentiableAt_list_prod (P.b.take P.m) (fun b s => Gamma (b - s))
    fun b hb => (differentiableAt_Gamma _ fun k hk =>
      hz.1 b hb k (by linear_combination -hk)).comp z
      (differentiableAt_id.const_sub b)
  have hA := differentiableAt_list_prod (P.a.take P.n) (fun a s => Gamma (1 - a + s))
    fun a ha => (differentiableAt_Gamma _ fun k hk =>
      hz.2 a ha k (by linear_combination hk)).comp z
      (differentiableAt_id.const_add (1 - a))
  have hC := differentiableAt_list_prod (P.b.drop P.m) (fun b s => (Gamma (1 - b + s))⁻¹)
    fun b _ => (differentiable_one_div_Gamma _).comp z
      (differentiableAt_id.const_add (1 - b))
  have hD := differentiableAt_list_prod (P.a.drop P.n) (fun a s => (Gamma (a - s))⁻¹)
    fun a _ => (differentiable_one_div_Gamma _).comp z
      (differentiableAt_id.const_sub a)
  have he : DifferentiableAt ℂ (fun s => exp (s * w)) z :=
    (differentiableAt_id.mul_const w).cexp
  exact ((((hB.mul hA).mul hC).mul hD).mul he).differentiableWithinAt

/-- All numerator poles lie in a horizontal strip of finite height. -/
private theorem exists_pole_im_bound (P : MeijerGParameters) :
    ∃ B > 0, ∀ q ∉ poleDomain P, |q.im| < B := by
  obtain ⟨B, hB⟩ := ((P.a ++ P.b).finite_toSet.image fun z : ℂ => |z.im|).bddAbove
  have h (z : ℂ) (hz : z ∈ P.a ++ P.b) : |z.im| < max 0 B + 1 := by
    have H := hB (mem_image_of_mem (fun z : ℂ => |z.im|) hz)
    exact H.trans_lt ((le_max_right 0 B).trans_lt (by linarith))
  refine ⟨max 0 B + 1, by positivity, fun q hq => ?_⟩
  rcases notMem_poleDomain hq with ⟨b, hb, k, rfl⟩ | ⟨a, ha, k, rfl⟩
  · simpa only [add_im, natCast_im, add_zero] using
      h b (List.mem_append_right _ (List.mem_of_mem_take hb))
  · simpa only [sub_im, natCast_im, one_im, sub_zero] using
      h a (List.mem_append_left _ (List.mem_of_mem_take ha))

/-- Coordinate separation from every pole keeps the whole connecting segment in the kernel domain.
-/
private theorem segment_mem_poleDomain_of_coordinates {P : MeijerGParameters}
    {u v : ℂ} (h : ∀ q ∉ poleDomain P, (q.re ≠ u.re ∧ u.re = v.re) ∨
      (q.im ≠ u.im ∧ u.im = v.im)) :
    segment ℝ u v ⊆ poleDomain P := by
  classical
  intro q hq
  by_contra hq'
  rw [segment_eq_image_lineMap] at hq
  obtain ⟨t, _, rfl⟩ := hq
  rcases h _ hq' with ⟨hne, he⟩ | ⟨hne, he⟩
  · exact hne (by simp [AffineMap.lineMap_apply_module', real_smul, mul_re, ← he])
  · exact hne (by simp [AffineMap.lineMap_apply_module', real_smul, mul_im, ← he])

/-- A pole-free truncation of the Meijer G contour closed on `Re z = r`, with winding numbers
determined by the sign of `d`. -/
private structure FiniteClosure (P : MeijerGParameters) (L : MeijerGContour) (d r : ℝ) where
  /-- The starting parameter of the truncated path. -/
  lower : ℝ
  /-- The ending parameter of the truncated path. -/
  upper : ℝ
  /-- The parameter interval is traversed in increasing order. -/
  ordered : lower ≤ upper
  /-- The truncated path avoids the poles of the kernel. -/
  avoids : MapsTo L.path (Icc lower upper) (poleDomain P)
  /-- The upper horizontal segment to the line `Re z = r` avoids all poles. -/
  top : segment ℝ (L.path upper) (point r (L.path upper).im) ⊆ poleDomain P
  /-- The vertical segment on `Re z = r` avoids all poles. -/
  closing : segment ℝ (point r (L.path upper).im) (point r (L.path lower).im) ⊆ poleDomain P
  /-- The lower horizontal segment back to the path avoids all poles. -/
  bottom : segment ℝ (point r (L.path lower).im) (L.path lower) ⊆ poleDomain P
  /-- The winding about `b + k` is `-1` for right closure with `Re(b + k) < r`, and zero
  otherwise. -/
  lower_winding : ∀ b ∈ P.b.take P.m, ∀ k : ℕ,
    Cycle.windingNumber (b + k) (L.closedCycle ordered r) =
      if 0 < d ∧ d * (b + k).re < d * r then -1 else 0
  /-- The winding about `a - 1 - k` is one for left closure with `Re(a - 1 - k) > r`, and zero
  otherwise. -/
  upper_winding : ∀ a ∈ P.a.take P.n, ∀ k : ℕ,
    Cycle.windingNumber (a - 1 - k) (L.closedCycle ordered r) =
      if d < 0 ∧ d * (a - 1 - k).re < d * r then 1 else 0

/-- Two finite closures with equal pole windings give equal closed kernel integrals. -/
private theorem finiteAbridgedIntegral_eq {P : MeijerGParameters} {L M : MeijerGContour}
    {d r : ℝ} (C : FiniteClosure P L d r) (D : FiniteClosure P M d r) (w : ℂ) :
    (∫ t in C.lower..C.upper, deriv L.path t * meijerGKernelLog P w (L.path t)) +
        returnIntegral (meijerGKernelLog P w) (L.path C.upper) (L.path C.lower) r =
      (∫ t in D.lower..D.upper, deriv M.path t * meijerGKernelLog P w (M.path t)) +
        returnIntegral (meijerGKernelLog P w) (M.path D.upper) (M.path D.lower) r := by
  let S := poleDomain P
  let A := L.closedCycle C.ordered r
  let B := M.closedCycle D.ordered r
  have hA := L.isIn_closedCycle C.ordered C.avoids C.top C.closing C.bottom
  have hB := M.isIn_closedCycle D.ordered D.avoids D.top D.closing D.bottom
  have hF := differentiableOn_meijerGKernelLog P w
  have hW : (A - B).IsNullHomologous S := by
    refine Cycle.isNullHomologous_iff.mpr fun q hq => ?_
    rw [map_sub]
    rcases notMem_poleDomain hq with ⟨b, hb, k, rfl⟩ | ⟨a, ha, k, rfl⟩
    · exact sub_eq_zero.mpr ((C.lower_winding b hb k).trans (D.lower_winding b hb k).symm)
    · exact sub_eq_zero.mpr ((C.upper_winding a ha k).trans (D.upper_winding a ha k).symm)
  have hIn : (A - B).IsIn S := by
    rw [sub_eq_add_neg]
    exact hA.add (Cycle.isIn_neg_iff.mpr hB)
  have hI := Cycle.homologyCauchyTheorem (isOpen_poleDomain P) hIn hF hW
  rw [map_sub] at hI
  have he := sub_eq_zero.mp hI
  rw [L.integral_closedCycle C.ordered hF.continuousOn C.avoids C.top C.closing C.bottom,
    M.integral_closedCycle D.ordered hF.continuousOn D.avoids D.top D.closing D.bottom] at he
  exact he

/-- A vertical contour can be truncated at prescribed heights and closed on a suitable vertical
line. -/
private theorem choose_verticalClosure {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (hk : L.kind = .vertical) {d r T : ℝ} (hd : d = 1 ∨ d = -1)
    (hR : ∀ q ∉ poleDomain P, q.re ≠ r) {U : ℝ} {u v : ℂ}
    (hlo : ∀ t : ℝ, t ≤ -U → L.path t = u + I * t)
    (hhi : ∀ t : ℝ, U ≤ t → L.path t = v + I * t)
    (hbounded : ∀ t : ℝ, d * (L.path t).re ≤ d * r)
    (hT : ∀ q ∉ poleDomain P, |q.im| < T)
    (ha : -T - u.im ≤ -U) (hb : U ≤ T - v.im) (hab : -T - u.im ≤ T - v.im) :
    ∃ C : FiniteClosure P L d r, C.lower = -T - u.im ∧ C.upper = T - v.im := by
  let a := -T - u.im
  let b := T - v.im
  have ha_im : (L.path a).im = -T := by
    rw [hlo a ha]
    simp [a, mul_im]
  have hb_im : (L.path b).im = T := by
    rw [hhi b hb]
    simp [b, mul_im]
  have hMaps : MapsTo L.path (Icc a b) (poleDomain P) := fun t _ =>
    ⟨fun c hc k => hL.2.2.1.1 c hc k t, fun c hc k => hL.2.2.1.2 c hc k t⟩
  have h₁ : segment ℝ (L.path b) (point r (L.path b).im) ⊆ poleDomain P :=
    segment_mem_poleDomain_of_coordinates fun q hq =>
      Or.inr ⟨by rw [hb_im]; exact (abs_lt.mp (hT q hq)).2.ne, by simp⟩
  have h₂ : segment ℝ (point r (L.path b).im) (point r (L.path a).im) ⊆ poleDomain P :=
    segment_mem_poleDomain_of_coordinates fun q hq => Or.inl ⟨by simpa using hR q hq, by simp⟩
  have h₃ : segment ℝ (point r (L.path a).im) (L.path a) ⊆ poleDomain P :=
    segment_mem_poleDomain_of_coordinates fun q hq =>
      Or.inr ⟨by simp only [point_im, ha_im]; exact (abs_lt.mp (hT q hq)).1.ne', by simp⟩
  have hi {q κ : ℂ} (hq : q ∉ poleDomain P) (hLp : ∀ t, L.path t ≠ q)
      (hκ : Tendsto (fun S : ℝ => L.winding q S) atTop (𝓝 κ)) :
      Cycle.windingNumber q (L.closedCycle hab r) =
        if d * q.re < d * r then (if d < 0 then κ + 1 else κ) else 0 := by
    have hQlo : (L.path a).im < q.im := ha_im ▸ (abs_lt.mp (hT q hq)).1
    have hQhi : q.im < (L.path b).im := hb_im ▸ (abs_lt.mp (hT q hq)).2
    have hLT : d * q.re ≠ d * r := by
      rcases hd with h | h <;> simpa [h] using hR q hq
    rcases hLT.lt_or_gt with h | h
    · rw [ite_eq_left h]
      rcases hd with h | h
      · subst d
        simp only [one_mul, zero_lt_one, not_lt_of_gt, ite_false] at h ⊢
        exact windingNumber_closedCycle_eq_of_verticalTails hk hlo hhi hab ha hb
          h hQlo hQhi hLp hκ
      · subst d
        simp only [neg_mul, one_mul, neg_lt_neg_iff, neg_lt_zero.mpr one_pos, ite_true] at h ⊢
        let R := q.re + 1
        have hR : q.re < R := by dsimp [R]; linarith
        rw [windingNumber_closedCycle_left_eq_add_one hab h hR hQlo hQhi hLp,
          windingNumber_closedCycle_eq_of_verticalTails hk hlo hhi hab ha hb hR hQlo hQhi hLp hκ]
    · rw [ite_eq_right h.not_gt]
      exact windingNumber_closedCycle_eq_zero_of_re hab h (fun t _ => hbounded t)
  refine ⟨⟨a, b, hab, hMaps, h₁, h₂, h₃, ?_, ?_⟩, rfl, rfl⟩
  · intro c hc k
    have H := hL.2.2.2.1 c hc k
    simp [hk] at H
    rw [hi (lower_pole_notMem P hc k) (hL.2.2.1.1 c hc k) H]
    rcases hd with h | h <;> subst d <;> norm_num
  · intro c hc k
    have H := hL.2.2.2.2 c hc k
    simp [hk] at H
    rw [hi (upper_pole_notMem P hc k) (hL.2.2.1.2 c hc k) H]
    rcases hd with h | h <;> subst d <;> norm_num

/-- A loop with horizontal tails can be truncated and closed at a suitable common abscissa. -/
private theorem choose_horizontalClosure {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) {d r U : ℝ}
    (hd : (d = 1 ∧ L.kind = .rightLoop) ∨ (d = -1 ∧ L.kind = .leftLoop))
    (hR : ∀ q ∉ poleDomain P, q.re ≠ r) {u v : ℂ}
    (hlo : ∀ t : ℝ, t ≤ -U → L.path t = u - ((d * t : ℝ) : ℂ))
    (hhi : ∀ t : ℝ, U ≤ t → L.path t = v + ((d * t : ℝ) : ℂ))
    (hcenter : ∀ t ∈ Icc (-U) U, d * (L.path t).re ≤ d * r)
    (ha : d * (u.re - r) ≤ -U) (hb : U ≤ d * (r - v.re))
    (hab : d * (u.re - r) ≤ d * (r - v.re)) :
    ∃ C : FiniteClosure P L d r,
      C.lower = d * (u.re - r) ∧ C.upper = d * (r - v.re) := by
  let a := d * (u.re - r)
  let b := d * (r - v.re)
  have hdd : d * d = 1 := by rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hk : L.kind ≠ .vertical := by rcases hd with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have ha_re : (L.path a).re = r := by
    rw [hlo a ha, sub_re, ofReal_re]
    dsimp [a]
    rw [← mul_assoc, hdd, one_mul]
    ring
  have hb_re : (L.path b).re = r := by
    rw [hhi b hb, add_re, ofReal_re]
    dsimp [b]
    rw [← mul_assoc, hdd, one_mul]
    ring
  have hBound (t : ℝ) (ht : t ∈ Icc a b) : d * (L.path t).re ≤ d * r := by
    by_cases h : t ≤ -U
    · rw [hlo t h, sub_re, ofReal_re, mul_sub, ← mul_assoc, hdd, one_mul]
      dsimp [a] at ht
      linarith [ht.1]
    by_cases h' : U ≤ t
    · rw [hhi t h', add_re, ofReal_re, mul_add, ← mul_assoc, hdd, one_mul]
      dsimp [b] at ht
      linarith [ht.2]
    exact hcenter t ⟨(lt_of_not_ge h).le, (lt_of_not_ge h').le⟩
  have hMaps : MapsTo L.path (Icc a b) (poleDomain P) := fun t _ =>
    ⟨fun c hc k => hL.2.2.1.1 c hc k t, fun c hc k => hL.2.2.1.2 c hc k t⟩
  have h₁ : segment ℝ (L.path b) (point r (L.path b).im) ⊆ poleDomain P :=
    segment_mem_poleDomain_of_coordinates fun q hq => Or.inl ⟨hb_re ▸ hR q hq, by simp [hb_re]⟩
  have h₂ : segment ℝ (point r (L.path b).im) (point r (L.path a).im) ⊆ poleDomain P :=
    segment_mem_poleDomain_of_coordinates fun q hq => Or.inl ⟨by simpa using hR q hq, by simp⟩
  have h₃ : segment ℝ (point r (L.path a).im) (L.path a) ⊆ poleDomain P :=
    segment_mem_poleDomain_of_coordinates fun q hq =>
      Or.inl ⟨by simpa using hR q hq, by simp [ha_re]⟩
  have hi {q κ : ℂ} (hq : q ∉ poleDomain P) (hLp : ∀ t, L.path t ≠ q)
      (hκ : Tendsto (fun S : ℝ => L.winding q S) atTop (𝓝 κ)) :
      Cycle.windingNumber q (L.closedCycle hab r) = if d * q.re < d * r then κ else 0 := by
    have hLT : d * q.re ≠ d * r := by
      rcases hd with ⟨h, _⟩ | ⟨h, _⟩ <;> simpa [h] using hR q hq
    rcases hLT.lt_or_gt with h | h
    · rw [ite_eq_left h]
      exact windingNumber_closedCycle_eq_of_horizontalTails hk hdd hlo hhi hab ha hb
        ha_re hb_re h hLp hκ
    · rw [ite_eq_right h.not_gt]
      exact windingNumber_closedCycle_eq_zero_of_re hab h hBound
  refine ⟨⟨a, b, hab, hMaps, h₁, h₂, h₃, ?_, ?_⟩, rfl, rfl⟩
  · intro c hc k
    rw [hi (lower_pole_notMem P hc k) (hL.2.2.1.1 c hc k) (hL.2.2.2.1 c hc k)]
    rcases hd with ⟨h, hk⟩ | ⟨h, hk⟩ <;> subst d <;> norm_num [hk]
  · intro c hc k
    rw [hi (upper_pole_notMem P hc k) (hL.2.2.1.2 c hc k) (hL.2.2.2.2 c hc k)]
    rcases hd with ⟨h, hk⟩ | ⟨h, hk⟩ <;> subst d <;> norm_num [hk]

/-- The union of all numerator pole families is countable. -/
private theorem countable_poles (P : MeijerGParameters) : (poleDomain P)ᶜ.Countable := by
  let A := {a : ℂ // a ∈ P.a.take P.n}
  let B := {b : ℂ // b ∈ P.b.take P.m}
  have : Countable A := (P.a.take P.n).finite_toSet.countable.to_subtype
  have : Countable B := (P.b.take P.m).finite_toSet.countable.to_subtype
  have hl := Set.countable_iUnion (fun a : A => Set.countable_range (fun k : ℕ => a.val - 1 - k))
  have hr := Set.countable_iUnion (fun b : B => Set.countable_range (fun k : ℕ => b.val + k))
  refine (hr.union hl).mono fun q hq => ?_
  rcases notMem_poleDomain hq with ⟨b, hb, k, rfl⟩ | ⟨a, ha, k, rfl⟩
  · exact Or.inl (mem_iUnion.mpr ⟨⟨b, hb⟩, k, rfl⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨⟨a, ha⟩, k, rfl⟩)

/-- A shift avoiding all signed pole abscissas modulo the integers. -/
private def SeparatedFraction (P : MeijerGParameters) (d ρ : ℝ) : Prop :=
  ∀ q ∉ poleDomain P, ∀ k : ℤ, d * q.re ≠ ρ + k

/-- Countability of the poles leaves a shift avoiding all their signed abscissas modulo one. -/
private theorem exists_separatedFraction (P : MeijerGParameters) (d : ℝ) :
    ∃ ρ : ℝ, SeparatedFraction P d ρ := by
  let S := Set.image2 (fun (q : ℂ) (k : ℤ) => d * q.re - k) (poleDomain P)ᶜ univ
  have hS : S.Countable := (countable_poles P).image2 (countable_univ : (univ : Set ℤ).Countable) _
  obtain ⟨ρ, hρ⟩ := (hS.dense_compl ℝ).nonempty
  refine ⟨ρ, fun q hq k he => ?_⟩
  apply hρ
  exact ⟨q, hq, k, mem_univ _, by linarith⟩

/-- A separated shift gives translated vertical lines avoiding every pole. -/
private theorem separatedFraction_line_avoids {P : MeijerGParameters} {d ρ : ℝ}
    (hρ : SeparatedFraction P d ρ) (hd : d * d = 1) (N : ℕ) {q : ℂ} (hq : q ∉ poleDomain P) :
    q.re ≠ d * ((N : ℝ) + ρ) := by
  intro h
  apply hρ q hq (N : ℤ)
  rw [h, ← mul_assoc, hd, one_mul, Int.cast_natCast, add_comm]

/-- Separation modulo one keeps the corresponding sine factors nonzero. -/
private theorem separatedFraction_sin_ne_zero {P : MeijerGParameters} {d ρ : ℝ}
    (hρ : SeparatedFraction P d ρ) {q : ℂ} (hq : q ∉ poleDomain P) :
    Real.sin (π * (d * q.re - ρ)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  apply hρ q hq k
  have he : π * (d * q.re - ρ) = π * (k : ℝ) := by linarith
  linarith [mul_left_cancel₀ Real.pi_ne_zero he]

/-- The real coordinate of the path is bounded on its compact core. -/
private theorem exists_core_re_bound (L : MeijerGContour) (U : ℝ) :
    ∃ M : ℝ, ∀ t ∈ Icc (-U) U, |(L.path t).re| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_re.comp L.smooth.continuous).continuousOn (s := Icc (-U) U))
  exact ⟨M, fun t ht => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hM t ht⟩

/-- An admissible vertical path has bounded real coordinate on the full real line. -/
private theorem exists_vertical_re_bound {L : MeijerGContour} {U : ℝ} {u v : ℂ}
    (hlo : ∀ t : ℝ, t ≤ -U → L.path t = u + I * t)
    (hhi : ∀ t : ℝ, U ≤ t → L.path t = v + I * t) :
    ∃ M : ℝ, ∀ t : ℝ, |(L.path t).re| ≤ M := by
  obtain ⟨M, hM⟩ := exists_core_re_bound L U
  refine ⟨max M (max |u.re| |v.re|), fun t => ?_⟩
  by_cases h : t ≤ -U
  · rw [hlo t h]
    simp [mul_re, (le_max_left |u.re| |v.re|).trans (le_max_right M _)]
  by_cases h' : U ≤ t
  · rw [hhi t h']
    simp [mul_re, (le_max_right |u.re| |v.re|).trans (le_max_right M _)]
  exact (hM t ⟨(lt_of_not_ge h).le, (lt_of_not_ge h').le⟩).trans (le_max_left _ _)

/-- Multiplication by either sign is bounded above by the absolute value. -/
private theorem signed_re_le_abs {d x : ℝ} (hd : d = 1 ∨ d = -1) : d * x ≤ |x| := by
  rcases hd with rfl | rfl
  · simpa only [one_mul] using le_abs_self x
  · simpa only [neg_mul, one_mul] using neg_le_abs x

/-- A fixed real translate of the natural numbers tends to positive infinity. -/
private theorem tendsto_translated_natCast_atTop (ρ : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) + ρ) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- Sufficiently high symmetric truncations of a vertical contour admit finite closures. -/
private theorem eventually_vertical_closure {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (hk : L.kind = .vertical) {d r : ℝ} (hd : d = 1 ∨ d = -1)
    (hR : ∀ q ∉ poleDomain P, q.re ≠ r) {U : ℝ} (hU : 0 < U) {u v : ℂ}
    (hlo : ∀ t : ℝ, t ≤ -U → L.path t = u + I * t)
    (hhi : ∀ t : ℝ, U ≤ t → L.path t = v + I * t)
    (hbounded : ∀ t : ℝ, d * (L.path t).re ≤ d * r) :
    ∀ᶠ T : ℝ in atTop, ∃ C : FiniteClosure P L d r, C.lower = -T - u.im ∧ C.upper = T - v.im := by
  obtain ⟨B, _, hB⟩ := exists_pole_im_bound P
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (U + |u.im| + |v.im|)] with T hT h
  refine choose_verticalClosure hL hk hd hR hlo hhi hbounded (fun q hq => (hB q hq).trans_le hT)
    ?_ ?_ ?_ <;> linarith [neg_le_abs u.im, le_abs_self v.im, abs_nonneg v.im, abs_nonneg u.im]

/-- Separated translated abscissas eventually give finite closures of the horizontal tails. -/
private theorem eventually_horizontal_closure {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) {d ρ : ℝ}
    (hd : (d = 1 ∧ L.kind = .rightLoop) ∨ (d = -1 ∧ L.kind = .leftLoop))
    (hρ : SeparatedFraction P d ρ) {U : ℝ} (hU : 0 < U) {u v : ℂ}
    (hlo : ∀ t : ℝ, t ≤ -U → L.path t = u - ((d * t : ℝ) : ℂ))
    (hhi : ∀ t : ℝ, U ≤ t → L.path t = v + ((d * t : ℝ) : ℂ)) :
    ∀ᶠ N : ℕ in atTop, ∃ C : FiniteClosure P L d (d * ((N : ℝ) + ρ)),
      C.lower = d * u.re - ((N : ℝ) + ρ) ∧ C.upper = (N : ℝ) + ρ - d * v.re ∧
        L.path C.lower = point (d * ((N : ℝ) + ρ)) u.im ∧
        L.path C.upper = point (d * ((N : ℝ) + ρ)) v.im := by
  have hsign := hd.imp And.left And.left
  have hdd : d * d = 1 := by rcases hsign with rfl | rfl <;> norm_num
  obtain ⟨M, hM⟩ := exists_core_re_bound L U
  let T := max M (U + |u.re| + |v.re|)
  filter_upwards [(tendsto_translated_natCast_atTop ρ).eventually (eventually_ge_atTop T)]
    with N hN
  let x := (N : ℝ) + ρ
  let r := d * x
  have he : d * r = x := by dsimp only [r]; rw [← mul_assoc, hdd, one_mul]
  have hLeft : d * u.re - x ≤ -U := by
    have H := (le_max_right M (U + |u.re| + |v.re|)).trans hN
    linarith [signed_re_le_abs (x := u.re) hsign, abs_nonneg v.re]
  have hRight : U ≤ x - d * v.re := by
    have H := (le_max_right M (U + |u.re| + |v.re|)).trans hN
    linarith [signed_re_le_abs (x := v.re) hsign, abs_nonneg u.re]
  have ha : d * (u.re - r) ≤ -U := by simpa only [mul_sub, he] using hLeft
  have hb : U ≤ d * (r - v.re) := by simpa only [mul_sub, he] using hRight
  have hM' (t : ℝ) (ht : t ∈ Icc (-U) U) : d * (L.path t).re ≤ d * r := by
    rw [he]
    exact (signed_re_le_abs hsign).trans ((hM t ht).trans ((le_max_left _ _).trans hN))
  obtain ⟨C, hC₁, hC₂⟩ := choose_horizontalClosure hL hd
    (fun q hq => separatedFraction_line_avoids hρ hdd N hq) hlo hhi hM' ha hb
    (ha.trans ((neg_le_self hU.le).trans hb))
  change C.lower = d * (u.re - r) at hC₁
  change C.upper = d * (r - v.re) at hC₂
  refine ⟨C, by simpa only [mul_sub, he] using hC₁, by simpa only [mul_sub, he] using hC₂, ?_, ?_⟩
  · rw [hC₁, hlo _ ha]
    apply Complex.ext
    · simp only [sub_re, ofReal_re, point_re, ← mul_assoc, hdd, one_mul]
      ring
    · simp
  · rw [hC₂, hhi _ hb]
    apply Complex.ext
    · simp only [add_re, ofReal_re, point_re, ← mul_assoc, hdd, one_mul]
      ring
    · simp

/-- The Meijer G kernel pulled back to the path with its complex differential. -/
private abbrev pathIntegrand (P : MeijerGParameters) (w : ℂ) (L : MeijerGContour) (t : ℝ) : ℂ :=
  deriv L.path t * meijerGKernelLog P w (L.path t)

/-- The kernel on a vertical closing line with the upward differential `i dy`. -/
private abbrev closingLineIntegrand (P : MeijerGParameters) (w : ℂ) (r y : ℝ) : ℂ :=
  I * meijerGKernelLog P w (point r y)

/-- For a vertical convergence gap the kernel integral across a fixed horizontal width vanishes at
large heights. -/
private theorem tendsto_kernel_horizontal_integral (P : MeijerGParameters) (hP : P.Valid)
    (w : ℂ) (hδ : 0 < P.verticalGap w) (l r : ℝ) {d : ℝ} (hd : |d| = 1) :
    Tendsto (fun T : ℝ => ∫ x in l..r, meijerGKernelLog P w (point x (d * T))) atTop (𝓝 0) := by
  obtain ⟨C, _, K, T₀, hC⟩ :=
    exists_meijerGKernelLog_vertical_strip_bound P hP w (min l r) (max l r)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := (BarnesResidue.tendsto_one_add_pow_mul_exp_neg hδ K).const_mul (C * |r - l|)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop T₀] with T hT hT₀
  have he : |d * T| = T := by rw [abs_mul, hd, one_mul, abs_of_nonneg hT]
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
    (C := C * (1 + T) ^ K * Real.exp (-(P.verticalGap w * T)))
    (f := fun x => meijerGKernelLog P w (point x (d * T))) (fun x hx => by
      have hh := hC (point x (d * T)) (by simp only [point_im, he]; exact hT₀)
        (by simpa only [point_re, uIcc] using uIoc_subset_uIcc hx)
      simpa only [point_im, he] using hh)
  exact hNorm.trans_eq (by ring)

/-- For an integrable path kernel, canceling the vertical return gives convergence to the full
contour integral. -/
private theorem tendsto_vertical_closed_plus_line_of_integrable {P : MeijerGParameters}
    {L : MeijerGContour} (hP : P.Valid) (hk : L.kind = .vertical) {w : ℂ}
    (hw : MeijerGContourRegion P L.kind w) (hI : Integrable (pathIntegrand P w L)) {U : ℝ} {u v : ℂ}
    (hlo : ∀ t : ℝ, t ≤ -U → L.path t = u + I * t)
    (hhi : ∀ t : ℝ, U ≤ t → L.path t = v + I * t) (r : ℝ) :
    Tendsto (fun T : ℝ =>
      ((∫ t in (-T - u.im)..(T - v.im), pathIntegrand P w L t) +
        returnIntegral (meijerGKernelLog P w) (L.path (T - v.im)) (L.path (-T - u.im)) r) +
        ∫ y in -T..T, closingLineIntegrand P w r y) atTop (𝓝 (∫ t : ℝ, pathIntegrand P w L t)) := by
  have hgap : 0 < P.verticalGap w := sub_pos.mpr (show MeijerGContourRegion P .vertical w from
    hk ▸ hw).2
  have hBot : Tendsto (fun T : ℝ => -T - u.im) atTop atBot := by
    simpa only [sub_eq_add_neg] using
      tendsto_atBot_add_const_right _ (-u.im) tendsto_neg_atTop_atBot
  have hTop : Tendsto (fun T : ℝ => T - v.im) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right _ (-v.im) tendsto_id
  have hI := intervalIntegral_tendsto_integral hI hBot hTop
  have hU := tendsto_kernel_horizontal_integral P hP w hgap v.re r (d := 1) (by simp)
  have hD := tendsto_kernel_horizontal_integral P hP w hgap r u.re (d := -1) (by simp)
  have hS := (hI.add hU).add hD
  simp only [add_zero, one_mul, neg_one_mul] at hS
  refine hS.congr' ?_
  filter_upwards [hBot.eventually (eventually_le_atBot (-U)),
    hTop.eventually (eventually_ge_atTop U)] with T hA hB
  have hl : L.path (-T - u.im) = point u.re (-T) := by
    rw [hlo _ hA]
    apply Complex.ext <;> simp [mul_re, mul_im]
  have hu : L.path (T - v.im) = point v.re T := by
    rw [hhi _ hB]
    apply Complex.ext <;> simp [mul_re, mul_im]
  rw [returnIntegral_eq_coordinates, hl, hu]
  simp only [point_re, point_im, closingLineIntegrand, intervalIntegral.integral_symm (-T) T]
  ring

/-- In the vertical convergence region the closed integral plus its upward return tends to the
path integral. -/
private theorem tendsto_vertical_closed_plus_line {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (hk : L.kind = .vertical) {w : ℂ}
    (hw : MeijerGContourRegion P L.kind w) {U : ℝ} {u v : ℂ}
    (hlo : ∀ t : ℝ, t ≤ -U → L.path t = u + I * t)
    (hhi : ∀ t : ℝ, U ≤ t → L.path t = v + I * t) (r : ℝ) :
    Tendsto (fun T : ℝ =>
      ((∫ t in (-T - u.im)..(T - v.im), pathIntegrand P w L t) +
        returnIntegral (meijerGKernelLog P w) (L.path (T - v.im)) (L.path (-T - u.im)) r) +
        ∫ y in -T..T, closingLineIntegrand P w r y) atTop (𝓝 (∫ t : ℝ, pathIntegrand P w L t)) :=
  tendsto_vertical_closed_plus_line_of_integrable hL.1 hk hw
    (integrable_meijerG_contour hL hw) hlo hhi r

/-- The polynomial times exponential majorant in the height variable. -/
private abbrev heightWeight (δ : ℝ) (K : ℕ) (y : ℝ) : ℝ :=
  (1 + |y|) ^ K * Real.exp (-(δ * |y|))

/-- A separated sequence of vertical lines admits a kernel majorant with a prefactor tending to
zero. -/
private theorem exists_ray_kernel_majorant {P : MeijerGParameters} (hP : P.Valid)
    {w : ℂ} {d ρ : ℝ} (hρ : SeparatedFraction P d ρ)
    (hd : (d = 1 ∧ MeijerGContourRegion P .rightLoop w) ∨
      (d = -1 ∧ MeijerGContourRegion P .leftLoop w)) :
    ∃ K : ℕ, ∃ E : ℕ → ℝ, (∀ N, 0 ≤ E N) ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, ‖closingLineIntegrand P w (d * ((N : ℝ) + ρ)) y‖ ≤
        E N * heightWeight (P.verticalGap w) K y := by
  let x (N : ℕ) : ℝ := (N : ℝ) + ρ
  have hN := tendsto_translated_natCast_atTop ρ
  have h : ∃ C > 0, ∃ K : ℕ, ∃ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ y : ℝ,
      ‖meijerGKernelLog P w (point (d * x N) y)‖ ≤
        (C * (1 + x N) ^ K * Real.exp (-ε * x N)) * heightWeight (P.verticalGap w) K y := by
    rcases hd with ⟨rfl, hreg⟩ | ⟨rfl, hreg⟩
    · have hsin (b : ℂ) (hb : b ∈ P.b.take P.m) : Real.sin (π * (b.re - ρ)) ≠ 0 := by
        simpa only [Nat.cast_zero, add_zero, one_mul] using
          separatedFraction_sin_ne_zero hρ (lower_pole_notMem P hb 0)
      obtain ⟨C, hC, K, ε, hε, T, h⟩ := exists_meijerGKernelLog_right_line_bound P hP w hsin
        (hreg.imp_right fun h => ⟨h.1, h.2.2⟩)
      refine ⟨C, hC, K, ε, hε, (hN.eventually (eventually_ge_atTop T)).mono fun N hT y => ?_⟩
      simp only [one_mul]
      simpa only [point_re, point_im, heightWeight] using
        h (point (x N) y) (by rwa [point_re]) ⟨N, point_re _ _⟩
    · have hsin (a : ℂ) (ha : a ∈ P.a.take P.n) : Real.sin (π * (1 - a.re - ρ)) ≠ 0 := by
        have h := separatedFraction_sin_ne_zero hρ (upper_pole_notMem P ha 0)
        simpa only [Nat.cast_zero, sub_zero, sub_re, one_re, neg_one_mul, neg_sub] using h
      obtain ⟨C, hC, K, ε, hε, T, h⟩ := exists_meijerGKernelLog_left_line_bound P hP w hsin
        (hreg.imp_right fun h => ⟨h.1, h.2.2⟩)
      refine ⟨C, hC, K, ε, hε, (hN.eventually (eventually_ge_atTop T)).mono fun N hT y => ?_⟩
      simp only [neg_one_mul]
      simpa only [point_re, point_im, heightWeight, neg_neg, sub_neg_eq_add] using
        h (point (-x N) y) (by rwa [point_re, neg_neg]) ⟨N, by simp only [point_re, neg_neg, x]⟩
  obtain ⟨C, hC, K, ε, hε, hh⟩ := h
  let E (N : ℕ) : ℝ := C * (1 + |x N|) ^ K * Real.exp (-ε * |x N|)
  have hE : Tendsto E atTop (𝓝 0) := by
    have H := ((BarnesResidue.tendsto_one_add_pow_mul_exp_neg hε K).comp hN).const_mul C
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (0 : ℝ))] with N hN₀
    simp [E, x, abs_of_nonneg hN₀, mul_assoc]
  refine ⟨K, E, fun _ => by dsimp only [E]; positivity, hE, ?_⟩
  filter_upwards [hh, hN.eventually (eventually_ge_atTop (0 : ℝ))] with N hN₁ hN₀
  intro y
  have hx : 0 ≤ x N := hN₀
  simpa only [closingLineIntegrand, norm_mul, norm_I, one_mul, E, abs_of_nonneg hx]
    using hN₁ y

/-- The closing integral over a fixed height range tends to zero as the line recedes. -/
private theorem tendsto_closingLine_segment {P : MeijerGParameters} {w : ℂ}
    {d ρ : ℝ} {K : ℕ} {E : ℕ → ℝ} (hE₀ : ∀ N, 0 ≤ E N) (hE : Tendsto E atTop (𝓝 0))
    (hB : ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, ‖closingLineIntegrand P w (d * ((N : ℝ) + ρ)) y‖ ≤
      E N * heightWeight (P.verticalGap w) K y) (a b : ℝ) :
    Tendsto (fun N : ℕ => ∫ y in a..b, closingLineIntegrand P w (d * ((N : ℝ) + ρ)) y)
      atTop (𝓝 0) := by
  have hc : Continuous (heightWeight (P.verticalGap w) K) := by fun_prop
  obtain ⟨B, hBnd⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hc.continuousOn (s := uIcc a b))
  have hlim := hE.const_mul (|b - a| * B)
  rw [mul_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hB] with N hN
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := E N * B) (f := closingLineIntegrand P w (d * ((N : ℝ) + ρ))) (fun y hy => by
      have h := (le_abs_self (heightWeight (P.verticalGap w) K y)).trans
        (by simpa only [Real.norm_eq_abs] using hBnd y (uIoc_subset_uIcc hy))
      exact (hN y).trans (mul_le_mul_of_nonneg_left h (hE₀ N)))
  exact hNorm.trans_eq (by ring)

/-- A positive vertical gap gives integrability on distant closing lines and a uniform integral
estimate. -/
private theorem eventually_integrable_closingLine_of_vertical_gap {P : MeijerGParameters} {w : ℂ}
    {d ρ : ℝ} (hρ : SeparatedFraction P d ρ) (hd : d * d = 1) (hδ : 0 < P.verticalGap w)
    {K : ℕ} {E : ℕ → ℝ}
    (hB : ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, ‖closingLineIntegrand P w (d * ((N : ℝ) + ρ)) y‖ ≤
      E N * heightWeight (P.verticalGap w) K y) :
    ∀ᶠ N : ℕ in atTop, Integrable (closingLineIntegrand P w (d * ((N : ℝ) + ρ))) ∧
      ‖∫ y : ℝ, closingLineIntegrand P w (d * ((N : ℝ) + ρ)) y‖ ≤
        E N * (∫ y : ℝ, heightWeight (P.verticalGap w) K y) := by
  have hi : Integrable (heightWeight (P.verticalGap w) K) := by
    simpa only [heightWeight, neg_mul] using
      DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hδ K
  filter_upwards [hB] with N hN
  let r := d * ((N : ℝ) + ρ)
  have hy (y : ℝ) : point r y ∈ poleDomain P := by
    by_contra h
    exact separatedFraction_line_avoids hρ hd N h (point_re _ _)
  have H := (differentiableOn_meijerGKernelLog P w).continuousOn
  have hp : Continuous (point r) := continuous_const.add (ofRealCLM.continuous.mul continuous_const)
  have hc : Continuous (closingLineIntegrand P w r) := by
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun y => ?_)
    exact ((H _ (hy y)).continuousAt ((isOpen_poleDomain _).mem_nhds (hy y))).comp hp.continuousAt
  have hF := (hi.const_mul (E N)).mono' hc.aestronglyMeasurable (Eventually.of_forall hN)
  refine ⟨hF, (norm_integral_le_integral_norm _).trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hF.norm (hi.const_mul _) hN

/-- The truncated horizontal loop integral with a vertical return at the translated abscissa. -/
private def horizontalClosureIntegral (P : MeijerGParameters) (w : ℂ) (L : MeijerGContour)
    (d ρ : ℝ) (u v : ℂ) (N : ℕ) : ℂ :=
  (∫ t in (d * u.re - ((N : ℝ) + ρ))..((N : ℝ) + ρ - d * v.re), pathIntegrand P w L t) +
    ∫ y in v.im..u.im, closingLineIntegrand P w (d * ((N : ℝ) + ρ)) y

/-- The finite closure with prescribed endpoints computes the horizontal closure integral. -/
private theorem horizontalClosureIntegral_eq_finite {P : MeijerGParameters} {w : ℂ}
    {L : MeijerGContour} {d ρ : ℝ} {u v : ℂ} {N : ℕ}
    (C : FiniteClosure P L d (d * ((N : ℝ) + ρ)))
    (ha : C.lower = d * u.re - ((N : ℝ) + ρ)) (hb : C.upper = (N : ℝ) + ρ - d * v.re)
    (hA : L.path C.lower = point (d * ((N : ℝ) + ρ)) u.im)
    (hB : L.path C.upper = point (d * ((N : ℝ) + ρ)) v.im) :
    (∫ t in C.lower..C.upper, pathIntegrand P w L t) +
        returnIntegral (meijerGKernelLog P w) (L.path C.upper) (L.path C.lower)
          (d * ((N : ℝ) + ρ)) =
      horizontalClosureIntegral P w L d ρ u v N := by
  rw [hB, hA, returnIntegral_eq_segmentIntegral _ (point_re _ _) (point_re _ _),
    segmentIntegral_point_vertical, ha, hb]
  rfl

/-- The horizontal closures converge to the full loop integral in its convergence region. -/
private theorem tendsto_horizontal_closed {P : MeijerGParameters} {L : MeijerGContour} {w : ℂ}
    (hL : L.Admissible P) (hw : MeijerGContourRegion P L.kind w) {d ρ : ℝ}
    (hρ : SeparatedFraction P d ρ)
    (hd : (d = 1 ∧ L.kind = .rightLoop) ∨ (d = -1 ∧ L.kind = .leftLoop))
    (u v : ℂ) :
    Tendsto (horizontalClosureIntegral P w L d ρ u v) atTop
      (𝓝 (∫ t : ℝ, pathIntegrand P w L t)) := by
  have hCone : (d = 1 ∧ MeijerGContourRegion P .rightLoop w) ∨
      (d = -1 ∧ MeijerGContourRegion P .leftLoop w) :=
    hd.imp (fun ⟨h, hk⟩ => ⟨h, hk ▸ hw⟩) (fun ⟨h, hk⟩ => ⟨h, hk ▸ hw⟩)
  obtain ⟨K, E, hE₀, hE, hB⟩ := exists_ray_kernel_majorant hL.1 hρ hCone
  have hSeg := tendsto_closingLine_segment hE₀ hE hB v.im u.im
  have hN := tendsto_translated_natCast_atTop ρ
  have ha : Tendsto (fun N : ℕ => d * u.re - ((N : ℝ) + ρ)) atTop atBot := by
    simpa only [sub_eq_add_neg, add_comm (d * u.re), Function.comp_apply] using
      tendsto_atBot_add_const_right _ (d * u.re) (tendsto_neg_atTop_atBot.comp hN)
  have hb : Tendsto (fun N : ℕ => ((N : ℝ) + ρ) - d * v.re) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(d * v.re)) hN
  have hI := intervalIntegral_tendsto_integral (integrable_meijerG_contour hL hw) ha hb
  rw [← add_zero (∫ t : ℝ, pathIntegrand P w L t)]
  exact hI.add hSeg

/-- Two admissible vertical contours agree in their common convergence region. -/
private theorem integral_eq_of_vertical {P : MeijerGParameters} {L M : MeijerGContour} {w : ℂ}
    (hL : L.Admissible P) (hM : M.Admissible P)
    (hLk : L.kind = .vertical) (hMk : M.kind = .vertical)
    (hLw : MeijerGContourRegion P L.kind w) (hMw : MeijerGContourRegion P M.kind w) :
    (∫ t : ℝ, pathIntegrand P w L t) = ∫ t : ℝ, pathIntegrand P w M t := by
  obtain ⟨U, hU, u, v, hg⟩ := hL.2.1
  obtain ⟨V, hV, u', v', hg'⟩ := hM.2.1
  rw [hLk] at hg
  rw [hMk] at hg'
  obtain ⟨A, hA⟩ := exists_vertical_re_bound hg.1 hg.2
  obtain ⟨B, hB⟩ := exists_vertical_re_bound hg'.1 hg'.2
  obtain ⟨ρ, hρ⟩ := exists_separatedFraction P 1
  obtain ⟨N, hN⟩ := ((tendsto_translated_natCast_atTop ρ).eventually
    (eventually_ge_atTop (max A B))).exists
  let r := (N : ℝ) + ρ
  have hoff (q : ℂ) (hq : q ∉ poleDomain P) : q.re ≠ r := by
    simpa only [one_mul, r] using separatedFraction_line_avoids hρ (by norm_num) N hq
  have hBL (t : ℝ) : 1 * (L.path t).re ≤ 1 * r := by
    simp only [one_mul]
    exact (le_abs_self _).trans ((hA t).trans ((le_max_left _ _).trans hN))
  have hBM (t : ℝ) : 1 * (M.path t).re ≤ 1 * r := by
    simp only [one_mul]
    exact (le_abs_self _).trans ((hB t).trans ((le_max_right _ _).trans hN))
  have hC := eventually_vertical_closure hL hLk (Or.inl rfl) hoff hU hg.1 hg.2 hBL
  have hD := eventually_vertical_closure hM hMk (Or.inl rfl) hoff hV hg'.1 hg'.2 hBM
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_vertical_closed_plus_line hL hLk hLw hg.1 hg.2 r)
    (tendsto_vertical_closed_plus_line hM hMk hMw hg'.1 hg'.2 r) ?_
  filter_upwards [hC, hD] with T hCT hDT
  obtain ⟨C, hC₁, hC₂⟩ := hCT
  obtain ⟨D, hD₁, hD₂⟩ := hDT
  have he := finiteAbridgedIntegral_eq C D w
  rw [hC₁, hC₂, hD₁, hD₂] at he
  exact congrArg (· + ∫ y in -T..T, closingLineIntegrand P w r y) he

/-- The limiting winding of a vertical contour determines its finite closure index to the left of
the closing line. -/
private theorem exists_verticalClosure_winding_limit {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (hk : L.kind = .vertical) {r : ℝ} (C : FiniteClosure P L 1 r)
    {q : ℂ} (hq : q ∉ P.poleDomain) : ∃ c : ℂ, Tendsto (fun T => L.winding q T) atTop (𝓝 c) ∧
      Cycle.windingNumber q (L.closedCycle C.ordered r) = if q.re < r then c else 0 := by
  rcases notMem_poleDomain hq with ⟨b, hb, j, rfl⟩ | ⟨a, ha, j, rfl⟩
  · exact ⟨-1, by simpa [hk] using hL.2.2.2.1 b hb j,
      by simpa using C.lower_winding b hb j⟩
  · exact ⟨0, by simpa [hk] using hL.2.2.2.2 a ha j,
      by simpa only [one_pos.not_gt, false_and, ite_false, ite_self] using C.upper_winding a ha j⟩

/-- The difference of two closed contour integrals equals the enclosed residue contribution. -/
private theorem finiteVerticalClosure_sub_eq_residues {P Q : MeijerGParameters}
    {L M : MeijerGContour} (hL : L.Admissible P) (hM : M.Admissible Q)
    (hkL : L.kind = .vertical) (hkM : M.kind = .vertical)
    (hSub : Q.poleDomain ⊆ P.poleDomain) {r : ℝ} (C : FiniteClosure P L 1 r)
    (D : FiniteClosure Q M 1 r) {w : ℂ} {ι : Type*} (S : Finset ι) (pole : ι → ℂ)
    (hr : ∀ i ∈ S, (pole i).re < r)
    (hx : ∀ q ∉ P.poleDomain, ∀ {c d : ℂ},
      Tendsto (fun t => L.winding q t) atTop (𝓝 c) →
        Tendsto (fun t => M.winding q t) atTop (𝓝 d) →
          c - d = -∑ i ∈ S, (if q = pole i then 1 else 0 : ℂ))
    (K : ι → Cycle) (hK : ∀ i ∈ S, (K i).IsIn P.poleDomain)
    (hKw : ∀ i ∈ S, ∀ q ∉ P.poleDomain, Cycle.windingNumber q (K i) =
      if q = pole i then 1 else 0)
    (R : ι → ℂ) (hRi : ∀ i ∈ S, Cycle.integral (meijerGKernelLog P w) (K i) =
      -(2 * (π : ℂ) * I) * R i) :
    ((∫ t in C.lower..C.upper, pathIntegrand P w L t) +
        returnIntegral (meijerGKernelLog P w) (L.path C.upper) (L.path C.lower) r) -
      ((∫ t in D.lower..D.upper, pathIntegrand P w M t) +
        returnIntegral (meijerGKernelLog P w) (M.path D.upper) (M.path D.lower) r) =
      (2 * (π : ℂ) * I) * ∑ i ∈ S, R i := by
  classical
  let E := L.closedCycle C.ordered r - M.closedCycle D.ordered r + ∑ i ∈ S, K i
  have hA := L.isIn_closedCycle C.ordered C.avoids C.top C.closing C.bottom
  have hB := M.isIn_closedCycle D.ordered (fun _ hz => hSub (D.avoids hz))
    (D.top.trans hSub) (D.closing.trans hSub) (D.bottom.trans hSub)
  have hS : Cycle.IsIn (∑ i ∈ S, K i) P.poleDomain :=
    Cycle.isIn_iff.mpr ((Cycle.trace_sum_subset _ _).trans
      (iUnion₂_subset fun i hi => Cycle.isIn_iff.mp (hK i hi)))
  have hIn : E.IsIn P.poleDomain := by
    dsimp only [E]
    rw [sub_eq_add_neg]
    exact (hA.add (Cycle.isIn_neg_iff.mpr hB)).add hS
  have hW : E.IsNullHomologous P.poleDomain := by
    refine Cycle.isNullHomologous_iff.mpr fun q hq => ?_
    obtain ⟨c, hc, hC⟩ := exists_verticalClosure_winding_limit hL hkL C hq
    obtain ⟨d, hd, hD⟩ := exists_verticalClosure_winding_limit hM hkM D (fun h => hq (hSub h))
    have he : (∑ i ∈ S, Cycle.windingNumber q (K i)) = ∑ i ∈ S, (if q = pole i then 1 else 0 : ℂ) :=
      Finset.sum_congr rfl fun i hi => hKw i hi q hq
    simp only [E, map_add, map_sub, map_sum, he, hC, hD]
    by_cases h : q.re < r
    · simp only [h, ite_true, hx q hq hc hd, neg_add_cancel]
    · have hNone (i : ι) (hi : i ∈ S) : q ≠ pole i := fun e => h (e ▸ hr i hi)
      simp only [h, ite_false, sub_self, zero_add]
      exact Finset.sum_eq_zero fun i hi => ite_eq_right (hNone i hi)
  have hf := differentiableOn_meijerGKernelLog P w
  have hI := Cycle.homologyCauchyTheorem P.isOpen_poleDomain hIn hf hW
  have he : (∑ i ∈ S, Cycle.integral (meijerGKernelLog P w) (K i)) =
      -(2 * (π : ℂ) * I) * ∑ i ∈ S, R i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hRi
  dsimp only [E] at hI
  rw [map_add, map_sub, map_sum, he,
    L.integral_closedCycle C.ordered hf.continuousOn C.avoids C.top C.closing C.bottom,
    M.integral_closedCycle D.ordered hf.continuousOn (fun _ hz => hSub (D.avoids hz))
      (D.top.trans hSub) (D.closing.trans hSub) (D.bottom.trans hSub),
    neg_mul, add_neg_eq_zero] at hI
  exact hI

/-- The difference between two vertical contour integrals with a finite change of the
pole indices is the sum of the corresponding clockwise residue contributions. -/
theorem meijerG_integral_vertical_sub_eq_residues {P Q : MeijerGParameters} {L M : MeijerGContour}
    (hL : L.Admissible P) (hM : M.Admissible Q)
    (hkL : L.kind = .vertical) (hkM : M.kind = .vertical)
    (hSub : Q.poleDomain ⊆ P.poleDomain) {w : ℂ} (hw : MeijerGContourRegion P .vertical w)
    (hI : Integrable (fun t : ℝ => deriv M.path t * meijerGKernelLog P w (M.path t)))
    {ι : Type*} (S : Finset ι) (pole : ι → ℂ) (R : ι → ℂ)
    (hx : ∀ q ∉ P.poleDomain, ∀ {c d : ℂ},
      Tendsto (fun t => L.winding q t) atTop (𝓝 c) →
        Tendsto (fun t => M.winding q t) atTop (𝓝 d) →
          c - d = -∑ i ∈ S, (if q = pole i then 1 else 0 : ℂ))
    (hCircle : ∀ i ∈ S, ∃ K : Cycle, K.IsIn P.poleDomain ∧
      (∀ q ∉ P.poleDomain, Cycle.windingNumber q K = if q = pole i then 1 else 0) ∧
        Cycle.integral (meijerGKernelLog P w) K = -(2 * (π : ℂ) * I) * R i) :
    (∫ t : ℝ, deriv L.path t * meijerGKernelLog P w (L.path t)) -
      (∫ t : ℝ, deriv M.path t * meijerGKernelLog P w (M.path t)) =
        (2 * (π : ℂ) * I) * ∑ i ∈ S, R i := by
  classical
  obtain ⟨U, hU, u, v, hg⟩ := hL.2.1
  obtain ⟨V, hV, u', v', hg'⟩ := hM.2.1
  rw [hkL] at hg
  rw [hkM] at hg'
  obtain ⟨A, hA⟩ := exists_vertical_re_bound hg.1 hg.2
  obtain ⟨B, hB⟩ := exists_vertical_re_bound hg'.1 hg'.2
  obtain ⟨C, hC⟩ := (S.finite_toSet.image fun i => (pole i).re).bddAbove
  obtain ⟨ρ, hρ⟩ := exists_separatedFraction Q 1
  obtain ⟨N, hN⟩ := ((tendsto_translated_natCast_atTop ρ).eventually_gt_atTop
    (max (max A B) C)).exists
  let r := (N : ℝ) + ρ
  have hOff (q : ℂ) (hq : q ∉ Q.poleDomain) : q.re ≠ r := by
    simpa only [one_mul, r] using separatedFraction_line_avoids hρ (by norm_num) N hq
  have hBL (t : ℝ) : 1 * (L.path t).re ≤ 1 * r := by
    simp only [one_mul]
    exact (le_abs_self _).trans ((hA t).trans ((le_max_left A B).trans
      ((le_max_left (max A B) C).trans hN.le)))
  have hBM (t : ℝ) : 1 * (M.path t).re ≤ 1 * r := by
    simp only [one_mul]
    exact (le_abs_self _).trans ((hB t).trans ((le_max_right A B).trans
      ((le_max_left (max A B) C).trans hN.le)))
  have hR (i : ι) (hi : i ∈ S) : (pole i).re < r :=
    (hC (mem_image_of_mem _ hi)).trans_lt ((le_max_right _ _).trans_lt hN)
  have hLw : MeijerGContourRegion P L.kind w := hkL.symm ▸ hw
  have hMw : MeijerGContourRegion P M.kind w := hkM.symm ▸ hw
  have hCfin := eventually_vertical_closure hL hkL (Or.inl rfl)
    (fun q hq => hOff q (fun he => hq (hSub he))) hU hg.1 hg.2 hBL
  have hDfin := eventually_vertical_closure hM hkM (Or.inl rfl) hOff hV hg'.1 hg'.2 hBM
  have hLim := (tendsto_vertical_closed_plus_line hL hkL hLw hg.1 hg.2 r).sub
    (tendsto_vertical_closed_plus_line_of_integrable hL.1 hkM hMw hI hg'.1 hg'.2 r)
  refine tendsto_nhds_unique_of_eventuallyEq hLim tendsto_const_nhds ?_
  filter_upwards [hCfin, hDfin] with T hCT hDT
  obtain ⟨C', ha, hb⟩ := hCT
  obtain ⟨D', ha', hb'⟩ := hDT
  let K (i : ι) := if hi : i ∈ S then (hCircle i hi).choose else 0
  have hK (i : ι) (hi : i ∈ S) := (hCircle i hi).choose_spec
  have he := finiteVerticalClosure_sub_eq_residues hL hM hkL hkM hSub C' D' S pole hR hx K
    (fun i hi => by simpa only [K, dite_eq_left hi] using (hK i hi).1)
    (fun i hi => by simpa only [K, dite_eq_left hi] using (hK i hi).2.1)
    R (fun i hi => by simpa only [K, dite_eq_left hi] using (hK i hi).2.2)
  rw [ha, hb, ha', hb'] at he
  simpa only [Function.comp_apply, add_sub_add_right_eq_sub] using he

/-- The two horizontal tails of a loop have affine parametrizations with the prescribed sign. -/
private theorem signed_horizontal_tails {L : MeijerGContour} (hL : L.Geometry)
    {d : ℝ} (hd : (d = 1 ∧ L.kind = .rightLoop) ∨ (d = -1 ∧ L.kind = .leftLoop)) :
    ∃ U > 0, ∃ u v : ℂ,
      (∀ t : ℝ, t ≤ -U → L.path t = u - ((d * t : ℝ) : ℂ)) ∧
        ∀ t : ℝ, U ≤ t → L.path t = v + ((d * t : ℝ) : ℂ) := by
  rcases hd with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · simpa only [MeijerGContour.Geometry, hk, one_mul] using hL
  · simpa only [MeijerGContour.Geometry, hk, neg_one_mul, ofReal_neg,
      sub_neg_eq_add, ← sub_eq_add_neg] using hL

/-- The bottom entries with indices in the numerator block are precisely the entries of `take`. -/
theorem MeijerGParameters.mem_take_bottom_iff {P : MeijerGParameters} (hP : P.Valid) {b : ℂ} :
    b ∈ P.b.take P.m ↔ ∃ j : Fin P.m, b = P.b[j.val]! := by
  have hlen : (P.b.take P.m).length = P.m := by
    rw [List.length_take, min_eq_left (show P.m ≤ P.b.length from hP.1)]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hlen ▸ hj⟩, by rw [List.getElem_take, getElem!_pos]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.val, hlen.symm ▸ j.isLt, by rw [List.getElem_take, getElem!_pos]⟩

/-- Only finitely many indexed right poles lie to the left of a fixed abscissa. -/
private theorem finite_rightPolesBelow (P : MeijerGParameters) (r : ℝ) :
    {i : Fin P.m × ℕ | (P.b[i.1.val]! + i.2).re < r}.Finite := by
  classical
  let S (j : Fin P.m) := {i : Fin P.m × ℕ | i.1 = j ∧ (P.b[j.val]! + i.2).re < r}
  have hS (j : Fin P.m) : (S j).Finite := by
    obtain ⟨N, hN⟩ := exists_nat_gt (r - P.b[j.val]!.re)
    refine ((Finset.range N).finite_toSet.image fun k => (j, k)).subset ?_
    rintro ⟨i, k⟩ ⟨rfl, hk⟩
    have hkN : (k : ℝ) < N := by
      simp only [add_re, natCast_re] at hk
      linarith
    exact ⟨k, Finset.mem_range.mpr (Nat.cast_lt.mp hkN), rfl⟩
  refine (finite_iUnion hS).subset ?_
  intro i hi
  exact mem_iUnion.mpr ⟨i.1, rfl, hi⟩

/-- The distinct poles from the numerator bottom block. -/
@[expose]
def rightPoleSet (P : MeijerGParameters) : Set ℂ :=
  {z | ∃ b ∈ P.b.take P.m, ∃ n : ℕ, z = b + n}

/-- The potential bottom pole indexed by a numerator bottom parameter and its shift. -/
@[expose]
def rightPoleRepresentative (P : MeijerGParameters) (hP : P.Valid)
    (i : Fin P.m × ℕ) : rightPoleSet P :=
  ⟨P.b[i.1.val]! + (i.2 : ℂ), P.b[i.1.val]!,
    (MeijerGParameters.mem_take_bottom_iff hP).mpr ⟨i.1, rfl⟩, i.2, rfl⟩

/-- Every distinct potential bottom pole has at least one representing parameter and shift. -/
theorem surjective_rightPoleRepresentative (P : MeijerGParameters) (hP : P.Valid) :
    Function.Surjective (rightPoleRepresentative P hP) := by
  rintro ⟨z, b, hb, n, rfl⟩
  obtain ⟨j, rfl⟩ := (MeijerGParameters.mem_take_bottom_iff hP).mp hb
  exact ⟨(j, n), rfl⟩

/-- The distinct right poles to the left of the closing line, counting collisions once. -/
private noncomputable def distinctRightPolesBelow (P : MeijerGParameters)
    (hP : P.Valid) (r : ℝ) : Finset (rightPoleSet P) := by
  classical
  exact (finite_rightPolesBelow P r).toFinset.image (rightPoleRepresentative P hP)

/-- Membership in the finite set of right poles is characterized by the strict abscissa bound. -/
private theorem mem_distinctRightPolesBelow (P : MeijerGParameters)
    (hP : P.Valid) (r : ℝ) (z : rightPoleSet P) :
    z ∈ distinctRightPolesBelow P hP r ↔ z.1.re < r := by
  classical
  obtain ⟨i, rfl⟩ := surjective_rightPoleRepresentative P hP z
  simp only [distinctRightPolesBelow, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, he⟩
    exact (by rw [← he]; exact hj)
  · exact fun hz => ⟨i, hz, rfl⟩

/-- As the line recedes the finite sets exhaust the distinct right poles. -/
private theorem tendsto_distinctRightPolesBelow (P : MeijerGParameters)
    (hP : P.Valid) (ρ : ℝ) :
    Tendsto (fun N : ℕ => distinctRightPolesBelow P hP (N + ρ)) atTop atTop := by
  classical
  refine tendsto_atTop.mpr fun s => ?_
  have h (z : rightPoleSet P) : ∀ᶠ N : ℕ in atTop, z.1.re < (N : ℝ) + ρ :=
    (tendsto_translated_natCast_atTop ρ).eventually_gt_atTop _
  filter_upwards [s.eventually_all.mpr fun z _ => h z] with N hN
  exact fun z hz => (mem_distinctRightPolesBelow P hP _ _).mpr (hN z hz)

/-- Adding one compensating cycle for each distinct enclosed right pole gives a null-homologous
cycle. -/
private theorem isNullHomologous_rightClosure_with_distinctResidues {P : MeijerGParameters}
    {L : MeijerGContour} (hP : P.Valid) {r : ℝ} (C : FiniteClosure P L 1 r)
    (K : rightPoleSet P → Cycle)
    (hK : ∀ i q, q ∉ P.poleDomain → Cycle.windingNumber q (K i) = if q = i.1 then 1 else 0) :
    Cycle.IsNullHomologous
      (L.closedCycle C.ordered r + ∑ i ∈ distinctRightPolesBelow P hP r, K i) P.poleDomain := by
  classical
  refine Cycle.isNullHomologous_iff.mpr fun q hq => ?_
  rw [map_add, map_sum]
  simp only [hK _ q hq]
  rcases MeijerGParameters.notMem_poleDomain hq with ⟨b, hb, k, rfl⟩ | ⟨a, ha, k, rfl⟩
  · let p : rightPoleSet P := ⟨b + (k : ℂ), b, hb, k, rfl⟩
    have he (i : rightPoleSet P) : b + (k : ℂ) = i.1 ↔ p = i :=
      ⟨fun H => Subtype.ext H, fun H => congrArg Subtype.val H⟩
    rw [C.lower_winding b hb k]
    simp only [zero_lt_one, true_and, one_mul, he]
    let S := distinctRightPolesBelow P hP r
    have hs : (∑ i ∈ S, if p = i then (1 : ℂ) else 0) = if p ∈ S then 1 else 0 := by
      by_cases hp : p ∈ S
      · rw [Finset.sum_eq_single_of_mem p hp (fun i _ h => ite_eq_right h.symm)]
        simp [hp]
      · rw [ite_eq_right hp]
        refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
        intro he
        exact hp (by simpa only [← he] using hi)
    change (if (b + (k : ℂ)).re < r then (-1 : ℂ) else 0) +
      (∑ i ∈ S, if p = i then (1 : ℂ) else 0) = 0
    rw [hs]
    have hmem : p ∈ S ↔ (b + (k : ℂ)).re < r := mem_distinctRightPolesBelow P hP r p
    by_cases h : (b + (k : ℂ)).re < r
    · rw [ite_eq_left h, ite_eq_left (hmem.mpr h), neg_add_cancel]
    · rw [ite_eq_right h, ite_eq_right (fun hp => h (hmem.mp hp)), zero_add]
  · rw [C.upper_winding a ha k]
    have he (i : rightPoleSet P) : a - 1 - (k : ℂ) ≠ i.1 := by
      obtain ⟨z, b, hb, n, rfl⟩ := i
      intro H
      exact hP.2.2 a ha b hb (k + n) (by push_cast; linear_combination H)
    simp only [one_pos.not_gt, false_and, ite_false, he, Finset.sum_const_zero, add_zero]

/-- A finite right closure integrates to the signed sum of contributions at distinct right poles.
-/
private theorem integral_rightClosure_eq_distinctResidues {P : MeijerGParameters}
    {L : MeijerGContour} {w : ℂ} (hP : P.Valid) {r : ℝ} (C : FiniteClosure P L 1 r)
    (K : rightPoleSet P → Cycle) (hIn : ∀ i, (K i).IsIn P.poleDomain)
    (hK : ∀ i q, q ∉ P.poleDomain → Cycle.windingNumber q (K i) = if q = i.1 then 1 else 0)
    (R : rightPoleSet P → ℂ) (hR : ∀ i,
      Cycle.integral (meijerGKernelLog P w) (K i) = -(2 * (π : ℂ) * I) * R i) :
    (∫ t in C.lower..C.upper, pathIntegrand P w L t) +
        returnIntegral (meijerGKernelLog P w) (L.path C.upper) (L.path C.lower) r =
      (2 * (π : ℂ) * I) * ∑ i ∈ distinctRightPolesBelow P hP r, R i := by
  let S := ∑ i ∈ distinctRightPolesBelow P hP r, K i
  have hS : S.IsIn P.poleDomain := Cycle.isIn_iff.mpr ((Cycle.trace_sum_subset _ _).trans
    (iUnion₂_subset fun i _ => Cycle.isIn_iff.mp (hIn i)))
  have hL := L.isIn_closedCycle C.ordered C.avoids C.top C.closing C.bottom
  have hD := differentiableOn_meijerGKernelLog P w
  have H := Cycle.homologyCauchyTheorem P.isOpen_poleDomain (hL.add hS) hD
    (isNullHomologous_rightClosure_with_distinctResidues hP C K hK)
  rw [map_add, map_sum, L.integral_closedCycle C.ordered hD.continuousOn C.avoids
    C.top C.closing C.bottom] at H
  simp only [hR] at H
  rw [← Finset.mul_sum, neg_mul, add_neg_eq_zero] at H
  exact H

/-- A right loop sums the clockwise contributions at distinct bottom poles. A shared pole is
counted once, with its full local residue. -/
theorem meijerG_integral_eq_of_distinct_right_residue_sum {P : MeijerGParameters}
    {L : MeijerGContour} {w : ℂ} (hL : L.Admissible P) (hk : L.kind = .rightLoop)
    (hw : MeijerGContourRegion P L.kind w)
    {R : rightPoleSet P → ℂ} {sum : ℂ} (hSum : HasSum R sum)
    (hCircle : ∀ i : rightPoleSet P, ∃ K : Cycle, K.IsIn P.poleDomain ∧
      (∀ q ∉ P.poleDomain, Cycle.windingNumber q K = if q = i.1 then 1 else 0) ∧
      Cycle.integral (meijerGKernelLog P w) K = -(2 * (π : ℂ) * I) * R i) :
    (∫ t : ℝ, deriv L.path t * meijerGKernelLog P w (L.path t)) =
      (2 * (π : ℂ) * I) * sum := by
  classical
  choose K hIn hK hR using hCircle
  let hd : (1 : ℝ) = 1 ∧ L.kind = .rightLoop := ⟨rfl, hk⟩
  obtain ⟨ρ, hρ⟩ := exists_separatedFraction P 1
  obtain ⟨U, hU, u, v, hlo, hhi⟩ := signed_horizontal_tails hL.2.1 (Or.inl hd)
  have hC := eventually_horizontal_closure hL (Or.inl hd) hρ hU hlo hhi
  have hLim := (hSum.comp (tendsto_distinctRightPolesBelow P hL.1 ρ)).const_mul (2 * (π : ℂ) * I)
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_horizontal_closed hL hw hρ (Or.inl hd) u v) hLim ?_
  filter_upwards [hC] with N hCN
  obtain ⟨C, h₁, h₂, h₃, h₄⟩ := hCN
  have H := integral_rightClosure_eq_distinctResidues hL.1 C K hIn hK R hR
  rw [horizontalClosureIntegral_eq_finite C h₁ h₂ h₃ h₄] at H
  simpa only [Function.comp_apply, one_mul] using H

/-- The right-loop integral is the sum of the clockwise contributions at the simple bottom poles.
Each local cycle is positively oriented and its integral is minus the normalized contribution. -/
theorem meijerG_integral_eq_of_right_residue_sum {P : MeijerGParameters} {L : MeijerGContour}
    {w : ℂ} (hL : L.Admissible P) (hk : L.kind = .rightLoop)
    (hw : MeijerGContourRegion P L.kind w)
    (hInject : Function.Injective (fun i : Fin P.m × ℕ => P.b[i.1.val]! + i.2))
    {R : Fin P.m × ℕ → ℂ} {sum : ℂ} (hSum : HasSum R sum)
    (hCircle : ∀ i : Fin P.m × ℕ, ∃ K : Cycle, K.IsIn P.poleDomain ∧
      (∀ q ∉ P.poleDomain, Cycle.windingNumber q K =
        if q = P.b[i.1.val]! + i.2 then 1 else 0) ∧
      Cycle.integral (meijerGKernelLog P w) K = -(2 * (π : ℂ) * I) * R i) :
    (∫ t : ℝ, deriv L.path t * meijerGKernelLog P w (L.path t)) =
      (2 * (π : ℂ) * I) * sum := by
  let e : (Fin P.m × ℕ) ≃ rightPoleSet P := Equiv.ofBijective
    (rightPoleRepresentative P hL.1)
    ⟨fun i j h => hInject (congrArg Subtype.val h), surjective_rightPoleRepresentative P hL.1⟩
  have hSum' : HasSum (R ∘ e.symm) sum := e.symm.hasSum_iff.mpr hSum
  refine meijerG_integral_eq_of_distinct_right_residue_sum hL hk hw hSum' (fun z => ?_)
  obtain ⟨K, hIn, hW, hR⟩ := hCircle (e.symm z)
  have hPole : P.b[(e.symm z).1.val]! + ((e.symm z).2 : ℂ) = z.1 :=
    congrArg Subtype.val (e.apply_symm_apply z)
  exact ⟨K, hIn, fun q hq => by simpa only [hPole] using hW q hq, hR⟩

/-- Horizontal loops of the same type give equal integrals in their common convergence region. -/
private theorem integral_eq_of_horizontal {P : MeijerGParameters} {L M : MeijerGContour}
    {w : ℂ} {d : ℝ}
    (hL : L.Admissible P) (hM : M.Admissible P)
    (hLw : MeijerGContourRegion P L.kind w) (hMw : MeijerGContourRegion P M.kind w)
    (hLk : (d = 1 ∧ L.kind = .rightLoop) ∨ (d = -1 ∧ L.kind = .leftLoop))
    (hMk : (d = 1 ∧ M.kind = .rightLoop) ∨ (d = -1 ∧ M.kind = .leftLoop)) :
    (∫ t : ℝ, pathIntegrand P w L t) = ∫ t : ℝ, pathIntegrand P w M t := by
  obtain ⟨ρ, hρ⟩ := exists_separatedFraction P d
  obtain ⟨U, hU, u, v, hlo, hhi⟩ := signed_horizontal_tails hL.2.1 hLk
  obtain ⟨V, hV, u', v', hlo', hhi'⟩ := signed_horizontal_tails hM.2.1 hMk
  have hC := eventually_horizontal_closure hL hLk hρ hU hlo hhi
  have hD := eventually_horizontal_closure hM hMk hρ hV hlo' hhi'
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_horizontal_closed hL hLw hρ hLk u v)
    (tendsto_horizontal_closed hM hMw hρ hMk u' v') ?_
  filter_upwards [hC, hD] with N hCN hDN
  obtain ⟨C, hC₁, hC₂, hC₃, hC₄⟩ := hCN
  obtain ⟨D, hD₁, hD₂, hD₃, hD₄⟩ := hDN
  have he := finiteAbridgedIntegral_eq C D w
  rw [horizontalClosureIntegral_eq_finite C hC₁ hC₂ hC₃ hC₄,
    horizontalClosureIntegral_eq_finite D hD₁ hD₂ hD₃ hD₄] at he
  exact he

/-- A vertical contour and a horizontal loop give equal integrals where both converge. -/
private theorem integral_eq_vertical_horizontal {P : MeijerGParameters} {L M : MeijerGContour}
    {w : ℂ} {d : ℝ}
    (hL : L.Admissible P) (hM : M.Admissible P)
    (hLw : MeijerGContourRegion P L.kind w) (hMw : MeijerGContourRegion P M.kind w)
    (hLk : L.kind = .vertical)
    (hMk : (d = 1 ∧ M.kind = .rightLoop) ∨ (d = -1 ∧ M.kind = .leftLoop)) :
    (∫ t : ℝ, pathIntegrand P w L t) = ∫ t : ℝ, pathIntegrand P w M t := by
  have hd : d = 1 ∨ d = -1 := hMk.imp And.left And.left
  have hdd : d * d = 1 := by rcases hd with h | h <;> norm_num [h]
  obtain ⟨ρ, hρ⟩ := exists_separatedFraction P d
  obtain ⟨U, hU, u, v, hg⟩ := hL.2.1
  rw [hLk] at hg
  obtain ⟨A, hA⟩ := exists_vertical_re_bound hg.1 hg.2
  obtain ⟨V, hV, u', v', hlo', hhi'⟩ := signed_horizontal_tails hM.2.1 hMk
  have hGap : 0 < P.verticalGap w := sub_pos.mpr
    (show MeijerGContourRegion P .vertical w from hLk ▸ hLw).2
  have hCone : (d = 1 ∧ MeijerGContourRegion P .rightLoop w) ∨
      (d = -1 ∧ MeijerGContourRegion P .leftLoop w) :=
    hMk.imp (fun ⟨h, hk⟩ => ⟨h, hk ▸ hMw⟩) (fun ⟨h, hk⟩ => ⟨h, hk ▸ hMw⟩)
  obtain ⟨K, E, _, hE, hB⟩ := exists_ray_kernel_majorant hL.1 hρ hCone
  have hLine := eventually_integrable_closingLine_of_vertical_gap hρ hdd hGap hB
  let r (N : ℕ) : ℝ := d * ((N : ℝ) + ρ)
  have hLineLimit : Tendsto (fun N => ∫ y : ℝ, closingLineIntegrand P w (r N) y) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H := hE.mul_const (∫ y : ℝ, heightWeight (P.verticalGap w) K y)
    rw [zero_mul] at H
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hLine.mono fun _ h => h.2) H
  have hMfinite := eventually_horizontal_closure hM hMk hρ hV hlo' hhi'
  have hN := (tendsto_translated_natCast_atTop ρ).eventually (eventually_ge_atTop A)
  have heq : ∀ᶠ N in atTop,
      (∫ t : ℝ, pathIntegrand P w L t) =
        horizontalClosureIntegral P w M d ρ u' v' N +
          ∫ y : ℝ, closingLineIntegrand P w (r N) y := by
    filter_upwards [hLine, hMfinite, hN] with N hLN hMN hAN
    obtain ⟨D, hD₁, hD₂, hD₃, hD₄⟩ := hMN
    have hDR (t : ℝ) : d * (L.path t).re ≤ d * r N := by
      dsimp only [r]
      rw [← mul_assoc, hdd, one_mul]
      exact (signed_re_le_abs hd).trans ((hA t).trans hAN)
    have hCT := eventually_vertical_closure hL hLk hd
      (fun q hq => separatedFraction_line_avoids hρ hdd N hq) hU hg.1 hg.2 hDR
    have hVlim := tendsto_vertical_closed_plus_line hL hLk hLw hg.1 hg.2 (r N)
    have hRlim := intervalIntegral_tendsto_integral hLN.1 tendsto_neg_atTop_atBot tendsto_id
    refine tendsto_nhds_unique_of_eventuallyEq hVlim (tendsto_const_nhds.add hRlim) ?_
    filter_upwards [hCT] with T hC
    obtain ⟨C, hC₁, hC₂⟩ := hC
    have he := finiteAbridgedIntegral_eq C D w
    rw [horizontalClosureIntegral_eq_finite D hD₁ hD₂ hD₃ hD₄, hC₁, hC₂] at he
    exact congrArg (· + ∫ y in -T..T, closingLineIntegrand P w (r N) y) he
  rw [← add_zero (∫ t : ℝ, pathIntegrand P w M t)]
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((tendsto_horizontal_closed hM hMw hρ hMk u' v').add hLineLimit) heq

/-- The left-loop and right-loop convergence regions are disjoint. -/
private theorem opposite_loop_regions_disjoint {P : MeijerGParameters} {w : ℂ}
    (hR : MeijerGContourRegion P .rightLoop w) (hL : MeijerGContourRegion P .leftLoop w) :
    False := by
  rcases hR with hR | ⟨hR, _, hR'⟩ <;> rcases hL with hL | ⟨hL, _, hL'⟩
  · omega
  · omega
  · omega
  · linarith

/-- Admissible Meijer G contours with convergence at the same logarithmic argument have
the same integral. The three contour classes use their respective winding orientations,
and the closing line integrals vanish under the corresponding convergence hypotheses. -/
theorem meijerGContour_integral_eq {P : MeijerGParameters} {w : ℂ} {L M : MeijerGContour}
    (hL : L.Admissible P) (hM : M.Admissible P)
    (hLw : MeijerGContourRegion P L.kind w) (hMw : MeijerGContourRegion P M.kind w) :
    (∫ t : ℝ, deriv L.path t * meijerGKernelLog P w (L.path t)) =
      ∫ t : ℝ, deriv M.path t * meijerGKernelLog P w (M.path t) := by
  rcases hk : L.kind with _ | _ | _ <;> rcases hm : M.kind with _ | _ | _
  · exact integral_eq_of_vertical hL hM hk hm hLw hMw
  · exact integral_eq_vertical_horizontal hL hM hLw hMw hk (Or.inl ⟨rfl, hm⟩)
  · exact integral_eq_vertical_horizontal hL hM hLw hMw hk (Or.inr ⟨rfl, hm⟩)
  · exact (integral_eq_vertical_horizontal hM hL hMw hLw hm (Or.inl ⟨rfl, hk⟩)).symm
  · exact integral_eq_of_horizontal hL hM hLw hMw (Or.inl ⟨rfl, hk⟩) (Or.inl ⟨rfl, hm⟩)
  · exact (opposite_loop_regions_disjoint (hk ▸ hLw) (hm ▸ hMw)).elim
  · exact (integral_eq_vertical_horizontal hM hL hMw hLw hm (Or.inr ⟨rfl, hk⟩)).symm
  · exact (opposite_loop_regions_disjoint (hm ▸ hMw) (hk ▸ hLw)).elim
  · exact integral_eq_of_horizontal hL hM hLw hMw (Or.inr ⟨rfl, hk⟩) (Or.inr ⟨rfl, hm⟩)

end DLMF.Hypergeometric
