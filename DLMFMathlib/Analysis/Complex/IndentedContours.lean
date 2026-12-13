/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.SeparatingContour
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import DLMFMathlib.Analysis.Complex.AbsolutelyContinuousContour
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Concat
import TauCeti.Analysis.Contour.Winding.Number.Translate
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Indented contours separating a pole set from the nonnegative integers

For a set of poles bounded to the right, with finitely many imaginary parts and finitely many
real poles in `[-1, ∞)`, a finite vertical shear clears a strip about the nonnegative real ray.
A second horizontal shear gives an upward contour when vertical tails are needed. For the
right loop, close each truncation at a half-integer real part. Moving the contour and base point
by the vertical shear preserves winding, and the undeformed truncation follows a clockwise
rectangle.
-/

public noncomputable section

open Complex Filter Set TauCeti.Contour
open scoped Topology

namespace Complex.IndentedContours

private def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] private theorem point_re (x y : ℝ) : (point x y).re = x := by simp [point]
@[simp] private theorem point_im (x y : ℝ) : (point x y).im = y := by simp [point]

private theorem point_re_im (z : ℂ) : point z.re z.im = z :=
  Complex.ext (point_re _ _) (point_im _ _)

private def verticalShear (g : ℝ → ℝ) (hg : Continuous g) : ℂ ≃ₜ ℂ where
  toFun z := point z.re (z.im + g z.re)
  invFun z := point z.re (z.im - g z.re)
  left_inv z := by
    change point (point _ _).re ((point _ _).im - g (point _ _).re) = z
    simp [point_re_im]
  right_inv z := by
    change point (point _ _).re ((point _ _).im + g (point _ _).re) = z
    simp [point_re_im]
  continuous_toFun := by
    dsimp only [point]
    exact (continuous_ofReal.comp continuous_re).add
      ((continuous_ofReal.comp (continuous_im.add (hg.comp continuous_re))).mul continuous_const)
  continuous_invFun := by
    dsimp only [point]
    exact (continuous_ofReal.comp continuous_re).add
      ((continuous_ofReal.comp (continuous_im.sub (hg.comp continuous_re))).mul continuous_const)

private def horizontalShear (f : ℝ → ℝ) (hf : Continuous f) : ℂ ≃ₜ ℂ where
  toFun z := point (z.re - f z.im) z.im
  invFun z := point (z.re + f z.im) z.im
  left_inv z := by
    change point ((point _ _).re + f (point _ _).im) (point _ _).im = z
    simp [point_re_im]
  right_inv z := by
    change point ((point _ _).re - f (point _ _).im) (point _ _).im = z
    simp [point_re_im]
  continuous_toFun := by
    dsimp only [point]
    exact (continuous_ofReal.comp (continuous_re.sub (hf.comp continuous_im))).add
      ((continuous_ofReal.comp continuous_im).mul continuous_const)
  continuous_invFun := by
    dsimp only [point]
    exact (continuous_ofReal.comp (continuous_re.add (hf.comp continuous_im))).add
      ((continuous_ofReal.comp continuous_im).mul continuous_const)

private theorem contDiff_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) :
    ContDiff ℝ 1 (fun t => point (x t) (y t)) :=
  (Complex.ofRealCLM.contDiff.comp hx).add
    ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)

@[simp] private theorem verticalShear_apply (g : ℝ → ℝ) (hg : Continuous g) (z : ℂ) :
    verticalShear g hg z = point z.re (z.im + g z.re) := rfl

@[simp] private theorem verticalShear_symm_apply (g : ℝ → ℝ) (hg : Continuous g) (z : ℂ) :
    (verticalShear g hg).symm z = point z.re (z.im - g z.re) := rfl

@[simp] private theorem horizontalShear_apply (f : ℝ → ℝ) (hf : Continuous f) (z : ℂ) :
    horizontalShear f hf z = point (z.re - f z.im) z.im := rfl

private theorem separatesPoleSets_of_partition {L : ℝ → ℂ} {P Q U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hcU : IsConnected U) (hcV : IsConnected V)
    (h : (range L)ᶜ = U ∪ V) (hd : Disjoint U V) (hP : P ⊆ U) (hQ : Q ⊆ V) :
    SeparatesPoleSets L P Q := by
  obtain ⟨u, hu⟩ := hcU.nonempty
  obtain ⟨v, hv⟩ := hcV.nonempty
  have hU' : U ⊆ (range L)ᶜ := h ▸ subset_union_left
  have hV' : V ⊆ (range L)ᶜ := h ▸ subset_union_right
  refine ⟨u, v, hU' hu, hV' hv, ?_, ?_, ?_⟩
  · intro he
    have hu' := mem_connectedComponentIn (hU' hu)
    have hv' := he.symm ▸ mem_connectedComponentIn (hV' hv)
    have hcomp : connectedComponentIn (range L)ᶜ u ⊆ U :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV
        hd (h ▸ connectedComponentIn_subset _ _) ⟨u, hu', hu⟩
    exact disjoint_left.mp hd (hcomp hv') hv
  · exact hP.trans (hcU.isPreconnected.subset_connectedComponentIn hu hU')
  · exact hQ.trans (hcV.isPreconnected.subset_connectedComponentIn hv hV')

private theorem separatesPoleSets_comp_homeomorph_symm {L : ℝ → ℂ} {P Q U V : Set ℂ}
    (H : ℂ ≃ₜ ℂ) (hU : IsOpen U) (hV : IsOpen V) (hcU : IsConnected U) (hcV : IsConnected V)
    (h : (range L)ᶜ = U ∪ V) (hd : Disjoint U V)
    (hP : MapsTo H P U) (hQ : MapsTo H Q V) :
    SeparatesPoleSets (H.symm ∘ L) P Q := by
  have hcomp : (range (H.symm ∘ L))ᶜ = H ⁻¹' (range L)ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_range, Function.comp_apply, mem_preimage]
    exact not_congr ⟨fun ⟨t, ht⟩ => ⟨t, by rw [← ht, H.apply_symm_apply]⟩,
      fun ⟨t, ht⟩ => ⟨t, by rw [ht, H.symm_apply_apply]⟩⟩
  refine separatesPoleSets_of_partition (hU.preimage H.continuous)
    (hV.preimage H.continuous) ?_ ?_ (hcomp.trans (congrArg (preimage H) h))
    (disjoint_left.mpr fun _ hu hv => disjoint_left.mp hd hu hv) hP hQ
  · rw [← H.image_symm]
    exact hcU.image _ H.symm.continuous.continuousOn
  · rw [← H.image_symm]
    exact hcV.image _ H.symm.continuous.continuousOn

/-! ### Smooth shears of the pole sets -/

private theorem exists_pos_le_on_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ ε > 0, ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j s hj ih =>
    obtain ⟨ε, hε, hεf⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min ε (f j), lt_min hε (hf j (Finset.mem_insert_self _ _)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hεf i hi)

private theorem exists_cutoff_larger_than_finset (s : Finset ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ s, x < B := by
  refine ⟨1 + ∑ x ∈ s, |x|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro x hx
  have hle : |x| ≤ ∑ j ∈ s, |j| :=
    Finset.single_le_sum (f := fun j : ℝ => |j|) (fun j _ => abs_nonneg j) hx
  linarith [le_abs_self x]

private theorem exists_smooth_indentations (s : Finset ℝ) {c : ℝ}
    (hc : ∀ p ∈ s, c < p) (hN : ∀ p ∈ s, ∀ n : ℕ, p ≠ n) :
    ∃ (g : ℝ → ℝ) (R : ℝ), ContDiff ℝ 1 g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ p ∈ s, g p = 1) ∧
      g c = 0 ∧ (∀ n : ℕ, g n = 0) ∧ (∀ x ≥ R, g x = 0) := by
  classical
  have hClosed : IsClosed (range ((↑) : ℕ → ℝ)) := by
    have he : range ((↑) : ℕ → ℝ) = range ((↑) : ℤ → ℝ) ∩ Ici 0 := by
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨⟨(n : ℤ), by simp⟩, mem_Ici.mpr (Nat.cast_nonneg (α := ℝ) n)⟩
      · rintro ⟨⟨n, rfl⟩, hn⟩
        have hn' : 0 ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ n from hn)
        exact ⟨n.toNat, by exact_mod_cast Int.toNat_of_nonneg hn'⟩
    rw [he]
    exact Real.isClosedEmbedding_intCast.isClosed_range.inter isClosed_Ici
  have hlocal (p : ℝ) (hp : p ∈ s) :
      ∃ δ > 0, δ ≤ p - c ∧ ∀ n : ℕ, δ ≤ |(n : ℝ) - p| := by
    have hmem : p ∈ (range ((↑) : ℕ → ℝ))ᶜ := by
      rintro ⟨n, hn⟩
      exact hN p hp n hn.symm
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hClosed.isOpen_compl p hmem
    refine ⟨min r (p - c), lt_min hr (sub_pos.mpr (hc p hp)), min_le_right _ _, ?_⟩
    intro n
    refine (min_le_left _ _).trans ?_
    by_contra! h
    exact hsub (show (n : ℝ) ∈ Metric.ball p r by rwa [Metric.mem_ball, Real.dist_eq])
      ⟨n, rfl⟩
  let δ (p : ℝ) : ℝ := if hp : p ∈ s then Classical.choose (hlocal p hp) else 1
  have hδ (p : ℝ) (hp : p ∈ s) :
      0 < δ p ∧ δ p ≤ p - c ∧ ∀ n : ℕ, δ p ≤ |(n : ℝ) - p| := by
    simpa [δ, hp] using Classical.choose_spec (hlocal p hp)
  let bump (p x : ℝ) : ℝ := Real.smoothTransition (1 - ((x - p) / δ p) ^ 2)
  have hb (p : ℝ) : ContDiff ℝ 1 (bump p) := by
    refine Real.smoothTransition.contDiff.comp ?_
    fun_prop
  have hbzero {p x : ℝ} (hp : p ∈ s) (hx : δ p ≤ |x - p|) : bump p x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have hod : 1 ≤ |(x - p) / δ p| := by
      rw [abs_div, abs_of_pos (hδ p hp).1, le_div_iff₀ (hδ p hp).1, one_mul]
      exact hx
    nlinarith [sq_abs ((x - p) / δ p)]
  let g (x : ℝ) : ℝ := 1 - ∏ p ∈ s, (1 - bump p x)
  obtain ⟨B, hB, hBs⟩ := exists_cutoff_larger_than_finset
    (s.image fun p => p + δ p)
  refine ⟨g, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hprod : ContDiff ℝ 1 (fun x : ℝ => ∏ p ∈ s, (1 - bump p x)) := by
      exact contDiff_prod fun p _ => contDiff_const.sub (hb p)
    exact contDiff_const.sub hprod
  · intro x
    have hprod₀ : 0 ≤ ∏ p ∈ s, (1 - bump p x) :=
      Finset.prod_nonneg fun p _ => sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hprod₁ : ∏ p ∈ s, (1 - bump p x) ≤ 1 :=
      Finset.prod_le_one₀
        (fun p _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))
        (fun p _ => sub_le_self _ (Real.smoothTransition.nonneg _))
    exact ⟨sub_nonneg.mpr hprod₁, sub_le_self _ hprod₀⟩
  · intro p hp
    have hbself : bump p p = 1 := by simp [bump, Real.smoothTransition.one]
    have hz : (∏ j ∈ s, (1 - bump j p)) = 0 :=
      Finset.prod_eq_zero hp (by simp [hbself])
    simp [g, hz]
  · have he (p : ℝ) (hp : p ∈ s) : bump p c = 0 := by
      apply hbzero hp
      rw [abs_of_neg (sub_neg.mpr (hc p hp)), neg_sub]
      exact (hδ p hp).2.1
    have hh : (∏ p ∈ s, (1 - bump p c)) = 1 :=
      Finset.prod_eq_one fun p hp => by rw [he p hp, sub_zero]
    simp only [g, hh, sub_self]
  · intro n
    have he (p : ℝ) (hp : p ∈ s) : bump p n = 0 := hbzero hp ((hδ p hp).2.2 n)
    have hh : (∏ p ∈ s, (1 - bump p n)) = 1 :=
      Finset.prod_eq_one fun p hp => by rw [he p hp, sub_zero]
    simp only [g, hh, sub_self]
  · intro x hx
    have he (p : ℝ) (hp : p ∈ s) : bump p x = 0 := by
      have hh := hBs (p + δ p) (Finset.mem_image_of_mem _ hp)
      apply hbzero hp
      linarith [le_abs_self (x - p), hh]
    have hh : (∏ p ∈ s, (1 - bump p x)) = 1 :=
      Finset.prod_eq_one fun p hp => by rw [he p hp, sub_zero]
    simp only [g, hh, sub_self]

private structure SeparatingShears (P : Set ℂ) where
  baseline : ℝ
  baseline_neg : baseline < 0
  height : ℝ
  height_pos : 0 < height
  verticalShift : ℝ → ℝ
  horizontalShift : ℝ → ℝ
  verticalShift_contDiff : ContDiff ℝ 1 verticalShift
  horizontalShift_contDiff : ContDiff ℝ 1 horizontalShift
  verticalShift_natCast (n : ℕ) : verticalShift n = 0
  verticalShift_baseline : verticalShift baseline = 0
  verticalShift_tail : ∀ᶠ x in atTop, verticalShift x = 0
  horizontalShift_zero : horizontalShift 0 = 0
  horizontalShift_tails :
    (∀ᶠ y in atBot, horizontalShift y = 0) ∧ (∀ᶠ y in atTop, horizontalShift y = 0)
  outside_strip (z : ℂ) (hz : z ∈ P) : z.re < baseline ∨ height < |z.im + verticalShift z.re|
  left_of_line (z : ℂ) (hz : z ∈ P) : z.re - horizontalShift (z.im + verticalShift z.re) < baseline

private theorem exists_separatingShears (P : Set ℂ) (hRe₀ : ∃ R : ℝ, ∀ z ∈ P, z.re < R)
    (hRows : (Complex.im '' P).Finite) (hReal : {x : ℝ | -1 ≤ x ∧ (x : ℂ) ∈ P}.Finite)
    (hNat : ∀ n : ℕ, (n : ℂ) ∉ P) : Nonempty (SeparatingShears P) := by
  classical
  obtain ⟨R₀, hRe₀⟩ := hRe₀
  let R := max R₀ 1
  have hR : 1 ≤ R := le_max_right _ _
  have hRe (z : ℂ) (hz : z ∈ P) : z.re < R := (hRe₀ z hz).trans_le (le_max_left _ _)
  let rows := hRows.toFinset
  have hRows' (z : ℂ) (hz : z ∈ P) : z.im ∈ rows :=
    hRows.mem_toFinset.mpr (mem_image_of_mem _ hz)
  obtain ⟨A, hA, hAa⟩ := exists_cutoff_larger_than_finset (rows.image abs)
  have hIm (z : ℂ) (hz : z ∈ P) : |z.im| < A :=
    hAa _ (Finset.mem_image_of_mem _ (hRows' z hz))
  let candidates := hReal.toFinset
  obtain ⟨c, hc, hc0⟩ :=
    (Set.Ioo_infinite (show (-1 : ℝ) < 0 by norm_num)).exists_notMem_finset candidates
  let s := candidates.filter fun p => c < p
  have hsN (p : ℝ) (hp : p ∈ s) (k : ℕ) : p ≠ k := by
    intro he
    have hz : (p : ℂ) ∈ P := (hReal.mem_toFinset.mp (Finset.mem_filter.mp hp).1).2
    exact hNat k (by simpa only [he, Complex.ofReal_natCast] using hz)
  obtain ⟨η, hη, hηa⟩ := exists_pos_le_on_finset rows
    (fun x => if x = 0 then 1 else |x| / 4) (by intro x _; split_ifs <;> positivity)
  have hηim {z : ℂ} (hz : z ∈ P) (hi : z.im ≠ 0) : 4 * η ≤ |z.im| := by
    have hb := hηa z.im (hRows' z hz)
    simp only [ite_eq_right hi] at hb
    linarith
  obtain ⟨g₀, R₀, hg₀, hg₀B, hg₀s, hg₀c, hg₀N, hg₀T⟩ :=
    exists_smooth_indentations s (fun p hp => (Finset.mem_filter.mp hp).2) hsN
  let g (t : ℝ) : ℝ := 2 * η * g₀ t
  have hg (t : ℝ) : 0 ≤ g t ∧ g t ≤ 2 * η := by
    obtain ⟨hg1, hg2⟩ := hg₀B t
    exact ⟨mul_nonneg (by positivity) hg1,
      mul_le_of_le_one_right (by positivity) hg2⟩
  let B := (A + 2 * η)^2 + 1
  let M := R + 2
  have hM : 0 < M := by dsimp [M]; linarith
  have hB : 1 ≤ B := by dsimp [B]; linarith [sq_nonneg (A + 2 * η)]
  let f (y : ℝ) : ℝ :=
    M * Real.smoothTransition ((y / η)^2) * Real.smoothTransition (B - y^2)
  have hf0 (y : ℝ) : 0 ≤ f y := by
    exact mul_nonneg (mul_nonneg hM.le (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.nonneg _)
  have hfM (y : ℝ) (hlo : η ≤ |y|) (hhi : |y| ≤ A + 2 * η) : f y = M := by
    have h1 : 1 ≤ (y / η)^2 := by
      have hh : 1 ≤ |y / η| := by rwa [abs_div, abs_of_pos hη, le_div_iff₀ hη, one_mul]
      nlinarith [sq_abs (y / η)]
    have h2 : 1 ≤ B - y^2 := by dsimp [B]; nlinarith [sq_abs y, abs_nonneg y]
    simp [f, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
  have hftail (y : ℝ) (hy : B ≤ |y|) : f y = 0 := by
    have hh : B - y^2 ≤ 0 := by nlinarith [sq_abs y, abs_nonneg y]
    simp [f, Real.smoothTransition.zero_of_nonpos hh]
  have hout (z : ℂ) (hz : z ∈ P) :
      z.re < c ∨ η < |z.im + g z.re| := by
    by_cases hzre : z.re < c
    · exact Or.inl hzre
    · right
      by_cases hi : z.im = 0
      · have hre : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
        have hk : z.re ∈ candidates := hReal.mem_toFinset.mpr
          ⟨by linarith [hc.1, le_of_not_gt hzre], hre.symm ▸ hz⟩
        have he : c ≠ z.re := fun h => hc0 (h ▸ hk)
        have hk' : z.re ∈ s := Finset.mem_filter.mpr ⟨hk, lt_of_le_of_ne (le_of_not_gt hzre) he⟩
        rw [hi, zero_add, show g z.re = 2 * η by simp [g, hg₀s _ hk'],
          abs_of_nonneg (by positivity : 0 ≤ 2 * η)]
        linarith
      · have htri := abs_sub_abs_le_abs_sub z.im (-g z.re)
        rw [abs_neg, sub_neg_eq_add, abs_of_nonneg (hg _).1] at htri
        linarith [hηim hz hi, (hg z.re).2]
  refine ⟨{
    baseline := c, baseline_neg := hc.2, height := η, height_pos := hη
    verticalShift := g, horizontalShift := f, verticalShift_contDiff := contDiff_const.mul hg₀
    horizontalShift_contDiff := ?_, verticalShift_natCast := fun n => by simp [g, hg₀N n]
    verticalShift_baseline := by simp [g, hg₀c]
    verticalShift_tail := (eventually_ge_atTop R₀).mono fun t ht => by simp [g, hg₀T t ht]
    horizontalShift_zero := by simp [f, Real.smoothTransition.zero]
    horizontalShift_tails := ?_, outside_strip := hout, left_of_line := ?_ }⟩
  · have H (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) :
        ContDiff ℝ 1 (fun y => Real.smoothTransition (F y)) :=
        Real.smoothTransition.contDiff.comp hF
    exact (contDiff_const.mul (H _ (by fun_prop))).mul (H _ (by fun_prop))
  · constructor
    · exact (eventually_le_atBot (-B)).mono fun y hy => hftail y (by
        rw [abs_of_nonpos (by linarith)]; linarith)
    · exact (eventually_ge_atTop B).mono fun y hy => hftail y (hy.trans (le_abs_self y))
  · intro z hz
    obtain h | h := hout z hz
    · exact (sub_le_self _ (hf0 _)).trans_lt h
    · have hIm' := hIm z hz
      have hy : |z.im + g z.re| ≤ A + 2 * η := by
        have h := abs_add_le (z.im) (g z.re)
        rw [abs_of_nonneg (hg _).1] at h
        linarith [(hg z.re).2]
      rw [hfM _ h.le hy]
      dsimp [M]
      linarith [hRe z hz, hc.1]

/-! ### Separation by the unbounded curves -/

private theorem isConnected_halfSpace_re_lt (x : ℝ) : IsConnected {z : ℂ | z.re < x} :=
  ⟨⟨point (x - 1) 0, by simp⟩,
    (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear x).isPreconnected⟩

private theorem isConnected_halfSpace_re_gt (x : ℝ) : IsConnected {z : ℂ | x < z.re} :=
  ⟨⟨point (x + 1) 0, by simp⟩,
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear x).isPreconnected⟩

private theorem exists_upward_of_shears {P : Set ℂ}
    (D : SeparatingShears P) : ∃ L : ℝ → ℂ,
    (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval L (-T) T) ∧
      SeparatesPoleSets L P {z | ∃ n : ℕ, z = n} ∧ HasVerticalTails L := by
  let H := (verticalShear D.verticalShift D.verticalShift_contDiff.continuous).trans
    (horizontalShear D.horizontalShift D.horizontalShift_contDiff.continuous)
  let L₀ := fun t => point D.baseline t
  let L := H.symm ∘ L₀
  have hdef (t : ℝ) :
      L t = point (D.baseline + D.horizontalShift t)
        (t - D.verticalShift (D.baseline + D.horizontalShift t)) := by
    dsimp [L, H, L₀, verticalShear, horizontalShear]
    simp
  have hsmooth : ContDiff ℝ 1 L := by
    have hEq : L = fun t => point (D.baseline + D.horizontalShift t)
        (t - D.verticalShift (D.baseline + D.horizontalShift t)) := funext hdef
    rw [hEq]
    have hf : ContDiff ℝ 1 (fun t => D.baseline + D.horizontalShift t) :=
      contDiff_const.add D.horizontalShift_contDiff
    exact contDiff_point hf (contDiff_id.sub (D.verticalShift_contDiff.comp hf))
  refine ⟨L, fun T _ => hsmooth.contDiffOn.absolutelyContinuousOnInterval,
    ?_, ⟨D.baseline, D.baseline, ?_, ?_⟩⟩
  · apply separatesPoleSets_comp_homeomorph_symm H
      (isOpen_lt continuous_re continuous_const) (isOpen_lt continuous_const continuous_re)
      (isConnected_halfSpace_re_lt D.baseline) (isConnected_halfSpace_re_gt D.baseline)
    · ext z
      have ht : z ∈ range L₀ ↔ z.re = D.baseline := by
        constructor
        · rintro ⟨t, rfl⟩; simp [L₀]
        · intro hz
          exact ⟨z.im, by
            change point D.baseline z.im = z
            rw [← hz, point_re_im]⟩
      simp only [mem_compl_iff, ht, mem_union, mem_ofPred_eq]
      exact ne_iff_lt_or_gt
    · apply disjoint_left.mpr
      intro z h h'
      exact lt_asymm (show z.re < D.baseline from h) (show D.baseline < z.re from h')
    · intro z hz
      change (H z).re < D.baseline
      simpa only [H, Homeomorph.trans_apply, verticalShear_apply, horizontalShear_apply,
        point_re, point_im] using D.left_of_line z hz
    · rintro _ ⟨n, rfl⟩
      change D.baseline < (H n).re
      simpa [H, D.verticalShift_natCast n, D.horizontalShift_zero] using D.baseline_neg.trans_le
        (Nat.cast_nonneg (α := ℝ) n)
  · filter_upwards [D.horizontalShift_tails.1] with t ht
    simp [hdef, point, ht, D.verticalShift_baseline]
  · filter_upwards [D.horizontalShift_tails.2] with t ht
    simp [hdef, point, ht, D.verticalShift_baseline]

private def rise (t : ℝ) : ℝ := t * Real.smoothTransition t

private theorem contDiff_rise : ContDiff ℝ 1 rise :=
  contDiff_id.mul Real.smoothTransition.contDiff

private theorem rise_of_nonpos {t : ℝ} (ht : t ≤ 0) : rise t = 0 := by
  simp [rise, Real.smoothTransition.zero_of_nonpos ht]

private theorem rise_of_one_le {t : ℝ} (ht : 1 ≤ t) : rise t = t := by
  simp [rise, Real.smoothTransition.one_of_one_le ht]

private theorem rise_mem_Icc {t : ℝ} (ht : 0 ≤ t) : rise t ∈ Icc 0 t :=
  ⟨mul_nonneg ht (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right ht (Real.smoothTransition.le_one _)⟩

private theorem exists_rise_eq {x : ℝ} (hx : 0 ≤ x) : ∃ t ≥ 0, rise t = x := by
  let T := max x 1
  have hT : 1 ≤ T := le_max_right _ _
  have hs := intermediate_value_Icc (show (0 : ℝ) ≤ T by linarith)
    contDiff_rise.continuous.continuousOn
  have hm : x ∈ Icc (rise 0) (rise T) := by
    rw [rise_of_nonpos le_rfl, rise_of_one_le hT]
    exact ⟨hx, le_max_left _ _⟩
  obtain ⟨t, ht, rfl⟩ := hs hm
  exact ⟨t, ht.1, rfl⟩

private def rightTemplate (c h t : ℝ) : ℂ :=
  point (c + rise (t - 1) + rise (-t - 1)) (h * (2 * Real.smoothTransition ((t + 1) / 2) - 1))

private theorem contDiff_rightTemplate (c h : ℝ) : ContDiff ℝ 1 (rightTemplate c h) := by
  unfold rightTemplate
  have hg (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
      ContDiff ℝ 1 (fun t => Real.smoothTransition (g t)) :=
    Real.smoothTransition.contDiff.comp hg
  have hR (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (fun t => rise (g t)) :=
    contDiff_rise.comp hg
  have h1 := hR (· - 1) (by fun_prop)
  have h2 := hR (fun t => -t - 1) (by fun_prop)
  have h3 := hg (fun t => (t + 1) / 2) (by fun_prop)
  exact contDiff_point (by fun_prop) (by fun_prop)

private theorem rightTemplate_of_le_neg_one (c h : ℝ) {t : ℝ} (ht : t ≤ -1) :
    rightTemplate c h t = point (c + rise (-t - 1)) (-h) := by
  rw [rightTemplate, rise_of_nonpos (by linarith : t - 1 ≤ 0), add_zero,
    Real.smoothTransition.zero_of_nonpos (by linarith : (t + 1) / 2 ≤ 0)]
  simp

private theorem rightTemplate_of_one_le (c h : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    rightTemplate c h t = point (c + rise (t - 1)) h := by
  rw [rightTemplate, rise_of_nonpos (by linarith : -t - 1 ≤ 0), add_zero,
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (t + 1) / 2)]
  congr 1
  ring

private theorem rightTemplate_of_mem_Icc (c h : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    rightTemplate c h t = point c (h * (2 * Real.smoothTransition ((t + 1) / 2) - 1)) := by
  rw [rightTemplate, rise_of_nonpos (by linarith [ht.2] : t - 1 ≤ 0),
    rise_of_nonpos (by linarith [ht.1] : -t - 1 ≤ 0)]
  simp

private theorem mem_range_rightTemplate_iff {c h : ℝ} (hh : 0 < h) {z : ℂ} :
    z ∈ range (rightTemplate c h) ↔
      (z.re = c ∧ |z.im| ≤ h) ∨ (c ≤ z.re ∧ |z.im| = h) := by
  constructor
  · rintro ⟨t, rfl⟩
    by_cases htl : t ≤ -1
    · right
      rw [rightTemplate_of_le_neg_one c h htl, point_re, point_im, abs_neg, abs_of_pos hh]
      exact ⟨le_add_of_nonneg_right (rise_mem_Icc (by linarith)).1, rfl⟩
    by_cases htr : 1 ≤ t
    · right
      rw [rightTemplate_of_one_le c h htr, point_re, point_im, abs_of_pos hh]
      exact ⟨le_add_of_nonneg_right (rise_mem_Icc (by linarith)).1, rfl⟩
    · left
      rw [rightTemplate_of_mem_Icc c h ⟨by linarith, by linarith⟩, point_re, point_im, abs_le]
      refine ⟨rfl, ?_, ?_⟩
      · nlinarith [Real.smoothTransition.nonneg ((t + 1) / 2)]
      · nlinarith [Real.smoothTransition.le_one ((t + 1) / 2)]
  · rintro (⟨hre, him⟩ | ⟨hre, him⟩)
    · let f (t : ℝ) := h * (2 * Real.smoothTransition ((t + 1) / 2) - 1)
      have hf : Continuous f :=
        continuous_const.mul ((continuous_const.mul
          (Real.smoothTransition.continuous.comp (by fun_prop))).sub continuous_const)
      have h₀ : f (-1) = -h := by simp [f, Real.smoothTransition.zero]
      have h₁ : f 1 = h := by norm_num [f, Real.smoothTransition.one]
      have hI : z.im ∈ Icc (f (-1)) (f 1) := by rw [h₀, h₁]; exact abs_le.mp him
      obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hf.continuousOn hI
      refine ⟨t, ?_⟩
      rw [rightTemplate_of_mem_Icc c h ht, ← hre]
      change point z.re (f t) = z
      rw [ht', point_re_im]
    · obtain ⟨t, ht, ht'⟩ := exists_rise_eq (sub_nonneg.mpr hre)
      by_cases hn : z.im ≤ 0
      · have hz : z.im = -h := by rw [abs_of_nonpos hn] at him; linarith
        refine ⟨-t - 1, ?_⟩
        rw [rightTemplate_of_le_neg_one c h (by linarith),
          show -(-t - 1) - 1 = t by ring, ht', show c + (z.re - c) = z.re by ring, ← hz,
          point_re_im]
      · have hz : z.im = h := by rwa [abs_of_pos (lt_of_not_ge hn)] at him
        refine ⟨t + 1, ?_⟩
        rw [rightTemplate_of_one_le c h (by linarith), add_sub_cancel_right, ht',
          show c + (z.re - c) = z.re by ring, ← hz, point_re_im]

private def outsideHalfStrip (c h : ℝ) : Set ℂ := {z | z.re < c ∨ h < |z.im|}

private def insideHalfStrip (c h : ℝ) : Set ℂ := {z | c < z.re ∧ |z.im| < h}

private theorem isOpen_outsideHalfStrip (c h : ℝ) : IsOpen (outsideHalfStrip c h) :=
  (isOpen_lt continuous_re continuous_const).union
    (isOpen_lt continuous_const continuous_im.abs)

private theorem isOpen_insideHalfStrip (c h : ℝ) : IsOpen (insideHalfStrip c h) :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_im.abs continuous_const)

private theorem isConnected_outsideHalfStrip (c h : ℝ) : IsConnected (outsideHalfStrip c h) := by
  let L : Set ℂ := {z | z.re < c}
  let A : Set ℂ := {z | h < z.im}
  let B : Set ℂ := {z | z.im < -h}
  have hA : IsPreconnected A :=
    (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear h).isPreconnected
  have hB : IsPreconnected B :=
    (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear (-h)).isPreconnected
  have hL : IsConnected L := isConnected_halfSpace_re_lt c
  have he : outsideHalfStrip c h = (L ∪ A) ∪ B := by
    ext z
    simp only [outsideHalfStrip, L, A, B, mem_ofPred_eq, mem_union, lt_abs]
    have : -z.im > h ↔ z.im < -h := by constructor <;> intro hy <;> linarith
    tauto
  rw [he]
  refine ⟨hL.nonempty.mono (subset_union_left.trans subset_union_left),
    IsPreconnected.union' ?_ (IsPreconnected.union' ?_ hL.isPreconnected hA) hB⟩
  · exact ⟨point (c - 1) (-h - 1), Or.inl (by simp [L]), by simp [B]⟩
  · exact ⟨point (c - 1) (h + 1), by simp [L], by simp [A]⟩

private theorem isConnected_insideHalfStrip (c : ℝ) {h : ℝ} (hh : 0 < h) :
    IsConnected (insideHalfStrip c h) := by
  refine ⟨⟨point (c + 1) 0, by simp [insideHalfStrip, hh]⟩, ?_⟩
  apply Convex.isPreconnected
  rw [show insideHalfStrip c h = ({z : ℂ | c < z.re} ∩ {z | -h < z.im}) ∩ {z | z.im < h} by
    ext z
    simp only [insideHalfStrip, mem_inter_iff, mem_ofPred_eq, abs_lt]
    tauto]
  exact ((convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear c).inter
    (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear (-h))).inter
    (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear h)

private theorem compl_range_rightTemplate {c h : ℝ} (hh : 0 < h) :
    (range (rightTemplate c h))ᶜ = outsideHalfStrip c h ∪ insideHalfStrip c h := by
  ext z
  simp only [mem_compl_iff, mem_range_rightTemplate_iff hh, outsideHalfStrip, insideHalfStrip,
    mem_union, mem_ofPred_eq]
  constructor
  · intro hn
    by_cases hx : z.re < c
    · exact Or.inl (Or.inl hx)
    by_cases hy : h < |z.im|
    · exact Or.inl (Or.inr hy)
    right
    constructor
    · exact lt_of_le_of_ne (le_of_not_gt hx) (fun he => hn (Or.inl ⟨he.symm, le_of_not_gt hy⟩))
    · exact lt_of_le_of_ne (le_of_not_gt hy) (fun he => hn (Or.inr ⟨le_of_not_gt hx, he⟩))
  · rintro ((hx | hy) | ⟨hx, hy⟩) (⟨hre, him⟩ | ⟨hre, him⟩) <;> linarith

private theorem disjoint_halfStripSides (c h : ℝ) :
    Disjoint (outsideHalfStrip c h) (insideHalfStrip c h) :=
  disjoint_left.mpr fun _ hx hz => hx.elim (fun h => lt_asymm h hz.1) (fun h => lt_asymm h hz.2)

private theorem rightTemplate_separation {P : Set ℂ} (D : SeparatingShears P) :
    SeparatesPoleSets
      ((verticalShear D.verticalShift D.verticalShift_contDiff.continuous).symm ∘
        rightTemplate D.baseline D.height)
      P {z | ∃ n : ℕ, z = n} := by
  let H := verticalShear D.verticalShift D.verticalShift_contDiff.continuous
  apply separatesPoleSets_comp_homeomorph_symm H
    (isOpen_outsideHalfStrip _ _) (isOpen_insideHalfStrip _ _)
    (isConnected_outsideHalfStrip _ _) (isConnected_insideHalfStrip _ D.height_pos)
    (compl_range_rightTemplate D.height_pos) (disjoint_halfStripSides _ _)
  · intro z hz
    simpa only [outsideHalfStrip, mem_ofPred_eq, H, verticalShear_apply, point_re, point_im] using
      D.outside_strip z hz
  · rintro _ ⟨n, rfl⟩
    have hn : D.baseline < (n : ℝ) := D.baseline_neg.trans_le (Nat.cast_nonneg _)
    simpa [insideHalfStrip, H, verticalShear, D.verticalShift_natCast n] using
      And.intro hn D.height_pos


/-! ### Winding of the closed truncations -/

open Complex.AbsolutelyContinuousContour

private def closeRight (γ : ℝ → ℂ) (T t : ℝ) : ℂ :=
  (1 - t) • γ T + t • γ (-T)

private def closedRight (γ : ℝ → ℂ) (T t : ℝ) : ℂ :=
  if t ≤ T then γ t else closeRight γ T (t - T)

private theorem eqOn_closedRight_left_of_nonneg (γ : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T) :
    EqOn (closedRight γ T) γ (uIcc (-T) T) :=
  eqOn_closeWithSegment_left γ (by linarith)

private theorem eqOn_closedRight_right (γ : ℝ → ℂ) (T : ℝ) :
    EqOn (closedRight γ T) (fun u => closeRight γ T (u - T)) (uIcc T (T + 1)) :=
  eqOn_closeWithSegment_right γ (-T) T

private theorem closedRight_closed (γ : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T) :
    closedRight γ T (-T) = closedRight γ T (T + 1) :=
  closeWithSegment_eq_endpoints γ (by linarith)

private theorem absolutelyContinuous_closedRight {γ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ (-T) T) :
    AbsolutelyContinuousOnInterval (closedRight γ T) (-T) (T + 1) :=
  absolutelyContinuous_closeWithSegment (by linarith) hγ

private theorem windingNumber_closedRight_eq_add {γ : ℝ → ℂ} {T : ℝ} {z : ℂ} (hT : 0 ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ (-T) T)
    (hz : z ∉ closedRight γ T '' uIcc (-T) (T + 1)) :
    windingNumber (closedRight γ T) (-T) (T + 1) z =
      windingNumber γ (-T) T z + windingNumber (closeRight γ T) 0 1 z :=
  windingNumber_closeWithSegment_eq_add (by linarith) hγ hz

private theorem windingNumber_verticalShear_symm {γ : ℝ → ℂ} {a b : ℝ}
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (p : ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hs : AbsolutelyContinuousOnInterval ((verticalShear g hg.continuous).symm ∘ γ) a b)
    (hp : verticalShear g hg.continuous p ∉ γ '' uIcc a b) :
    windingNumber ((verticalShear g hg.continuous).symm ∘ γ) a b p =
      windingNumber γ a b (verticalShear g hg.continuous p) := by
  let H := verticalShear g hg.continuous
  let γ₀ := fun t => γ t - H p
  let γ₁ := fun t => H.symm (γ t) - p
  have h₀ : AbsolutelyContinuousOnInterval γ₀ a b :=
    hγ.sub (contDiff_const (c := H p)).contDiffOn.absolutelyContinuousOnInterval
  have h₁ : AbsolutelyContinuousOnInterval γ₁ a b :=
    hs.sub (contDiff_const (c := p)).contDiffOn.absolutelyContinuousOnInterval
  have havoid (t : ℝ) (ht : t ∈ uIcc a b) : 0 ∉ segment ℝ (γ₀ t) (γ₁ t) := by
    have hr : (γ₀ t).re = (γ₁ t).re := by simp [γ₀, γ₁, H, sub_re]
    rw [segment_eq_image_lineMap]
    rintro ⟨s, hs, he⟩
    have hre := congrArg Complex.re he
    rw [AffineMap.lineMap_apply_module'] at hre
    simp only [add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, zero_re] at hre
    have hRe0 : (γ₀ t).re = 0 := by rwa [sub_re, ← hr, sub_self, mul_zero, zero_add] at hre
    have hre' : (γ t).re = p.re := by simpa [γ₀, H, sub_re, sub_eq_zero] using hRe0
    have heq : γ₀ t = γ₁ t := by
      apply Complex.ext hr
      simp only [γ₀, γ₁, sub_im, H, verticalShear_apply, verticalShear_symm_apply, point_im, hre']
      ring
    rw [← heq, AffineMap.lineMap_apply_module'] at he
    have hzero : γ₀ t = 0 := by simpa only [sub_self, smul_zero, zero_add] using he
    exact hp ⟨t, ht, sub_eq_zero.mp hzero⟩
  have hw := h₀.windingNumber_eq_of_notMem_segment h₁ (by simp [γ₀, hclosed])
    (by simp [γ₁, hclosed]) havoid
  have W₀ : windingNumber γ₀ a b 0 = windingNumber γ a b (H p) := by
    simpa [γ₀, sub_eq_add_neg] using windingNumber_translate (γ := γ) (a := a) (b := b)
      (z₀ := H p) (-H p)
  have W₁ : windingNumber γ₁ a b 0 = windingNumber (H.symm ∘ γ) a b p := by
    simpa [γ₁, Function.comp_def, sub_eq_add_neg] using
      windingNumber_translate (γ := H.symm ∘ γ) (a := a) (b := b) (z₀ := p) (-p)
  exact W₁.symm.trans (hw.trans W₀)

private theorem monotone_rise : Monotone rise := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · exact mul_le_mul hxy (Real.smoothTransition.monotone hxy)
      (Real.smoothTransition.nonneg _) (hx.trans hxy)
  · rw [rise_of_nonpos (le_of_not_ge hx)]
    by_cases hy : y ≤ 0
    · simp [rise_of_nonpos hy]
    · exact (rise_mem_Icc (le_of_not_ge hy)).1

private theorem windingNumber_rectBoundary_one_five {u v z : ℂ}
    (hz : z ∉ frontier (Rectangle u v)) :
    AbsolutelyContinuousOnInterval (rectBoundary u v) 1 5 ∧
      windingNumber (rectBoundary u v) 1 5 z = windingNumber (rectBoundary u v) 0 4 z := by
  let γ := rectBoundary u v
  have h04 : AbsolutelyContinuousOnInterval γ 0 4 :=
    (isPiecewiseC1On_rectBoundary u v).absolutelyContinuousOnInterval
  have h01 : AbsolutelyContinuousOnInterval γ 0 1 := h04.mono (by
    simp only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have h14 : AbsolutelyContinuousOnInterval γ 1 4 := h04.mono (by
    simp only [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  let σ : ℝ → ℝ := fun t => t - 4
  have hσ : ContDiff ℝ 1 σ := contDiff_id.sub contDiff_const
  have hσmono : Monotone σ := fun _ _ ht => sub_le_sub_right ht _
  have hσmap : MapsTo σ (uIcc 4 5) (uIcc 0 1) := by
    simp only [uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5), uIcc_of_le zero_le_one]
    intro t ht
    exact ⟨by dsimp [σ]; linarith [ht.1], by dsimp [σ]; linarith [ht.2]⟩
  have hγσ : γ ∘ σ = γ := funext (periodic_rectBoundary u v).sub_eq
  have hσac : AbsolutelyContinuousOnInterval σ 4 5 :=
    hσ.contDiffOn.absolutelyContinuousOnInterval
  have h45 : AbsolutelyContinuousOnInterval γ 4 5 :=
    hγσ ▸ h01.comp_monotoneOn hσac (hσmono.monotoneOn _) hσmap
  have havoid (a b : ℝ) : z ∉ γ '' uIcc a b := by
    rintro ⟨t, -, rfl⟩
    exact hz (rectBoundary_mem_frontier _)
  have he := h01.windingNumber_comp_of_monotoneOn hσac (by norm_num)
    (hσmono.monotoneOn _) (show σ 4 = 0 by norm_num [σ]) (show σ 5 = 1 by norm_num [σ])
    (havoid 0 1)
  rw [hγσ] at he
  refine ⟨h14.trans h45, ?_⟩
  rw [windingNumber_concat_absolutelyContinuous h14 h45 (havoid _ _) (havoid _ _),
    windingNumber_concat_absolutelyContinuous h01 h14 (havoid _ _) (havoid _ _), he, add_comm]

private theorem rightTemplate_endpoints {c h r : ℝ} (hr : 1 ≤ r - c) :
    let T := r - c + 1
    rightTemplate c h (-T) = point r (-h) ∧ rightTemplate c h T = point r h := by
  dsimp only
  constructor
  · rw [rightTemplate_of_le_neg_one c h (by linarith),
      show -(-(r - c + 1)) - 1 = r - c by ring, rise_of_one_le hr]
    congr 1
    ring
  · rw [rightTemplate_of_one_le c h (by linarith),
      show r - c + 1 - 1 = r - c by ring, rise_of_one_le hr]
    congr 1
    ring

set_option maxHeartbeats 1000000 in
private theorem windingNumber_closedRight_rightTemplate {c h r : ℝ} (hr : 1 ≤ r - c) {z : ℂ}
    (hz : z ∉ frontier (Rectangle (point c (-h)) (point r h))) :
    let T := r - c + 1
    let γ := closedRight (rightTemplate c h) T
    z ∉ γ '' uIcc (-T) (T + 1) ∧
      windingNumber γ (-T) (T + 1) z =
        -windingNumber (rectBoundary (point c (-h)) (point r h)) 0 4 z := by
  dsimp only
  let d := r - c
  have hd : 0 < d := by linarith
  let T := d + 1
  have hT : 2 ≤ T := by dsimp [T]; linarith
  let base := rightTemplate c h
  let γ := closedRight base T
  let A := point c (-h)
  let B := point r h
  let rect := rectBoundary A B
  have hz' : z ∉ frontier (Rectangle A B) := hz
  let μ (t : ℝ) := 4 + rise (-t - 1) / d - Real.smoothTransition ((t + 1) / 2) - rise (t - 1) / d
  let θ (t : ℝ) := μ t - (1 - 1 / d) * max (t - T) 0
  have hθleft {t : ℝ} (ht : t ≤ T) : θ t = μ t := by simp [θ, max_eq_right (sub_nonpos.mpr ht)]
  have hμbottom {t : ℝ} (ht : t ≤ -1) : μ t = 4 + rise (-t - 1) / d := by
    simp [μ, rise_of_nonpos (by linarith : t - 1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : (t + 1) / 2 ≤ 0)]
  have hμmiddle {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
      μ t = 4 - Real.smoothTransition ((t + 1) / 2) := by
    simp [μ, rise_of_nonpos (by linarith [ht.2] : t - 1 ≤ 0),
      rise_of_nonpos (by linarith [ht.1] : -t - 1 ≤ 0)]
  have hμtop {t : ℝ} (ht : 1 ≤ t) : μ t = 3 - rise (t - 1) / d := by
    dsimp only [μ]
    rw [rise_of_nonpos (by linarith : -t - 1 ≤ 0),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (t + 1) / 2)]
    ring
  have hθright {t : ℝ} (ht : T ≤ t) : θ t = 2 - (t - T) := by
    dsimp only [θ]
    rw [hμtop (by linarith), rise_of_one_le (by linarith), max_eq_left (sub_nonneg.mpr ht)]
    field_simp [hd.ne']
    dsimp [T]
    ring
  have hθ₀ : θ (-T) = 5 := by
    rw [hθleft (by linarith), hμbottom (by linarith), show -(-T) - 1 = d by dsimp [T]; ring,
      rise_of_one_le hr, div_self hd.ne']
    norm_num
  have hθ₁ : θ (T + 1) = 1 := by rw [hθright (by linarith)]; ring
  have hanti : Antitone θ := by
    intro x y hxy
    have H₀ := div_le_div_of_nonneg_right
      (monotone_rise (show -y - 1 ≤ -x - 1 by linarith)) hd.le
    have H₁ := Real.smoothTransition.monotone (show (x + 1) / 2 ≤ (y + 1) / 2 by linarith)
    have H₂ := div_le_div_of_nonneg_right
      (monotone_rise (show x - 1 ≤ y - 1 by linarith)) hd.le
    have H₃ : 0 ≤ 1 - 1 / d :=
      sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by simpa only [one_mul] using hr))
    have H₄ := mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_right hxy T) (le_rfl : (0 : ℝ) ≤ 0)) H₃
    dsimp only [θ, μ]
    linarith
  have hac : AbsolutelyContinuousOnInterval θ (-T) (T + 1) := by
    have hs (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
        ContDiff ℝ 1 (fun t => Real.smoothTransition (g t)) :=
      Real.smoothTransition.contDiff.comp hg
    have hμ : ContDiff ℝ 1 μ := by
      unfold μ
      have h₀ : ContDiff ℝ 1 (fun t : ℝ => rise (-t - 1)) :=
        contDiff_rise.comp (by fun_prop)
      have h₁ : ContDiff ℝ 1 (fun t : ℝ => rise (t - 1)) := contDiff_rise.comp (by fun_prop)
      have h₂ := hs (fun t => (t + 1) / 2) (by fun_prop)
      fun_prop
    have hright : ContDiff ℝ 1 (fun t : ℝ => 2 - (t - T)) := by fun_prop
    have hμac : AbsolutelyContinuousOnInterval μ (-T) T :=
      hμ.contDiffOn.absolutelyContinuousOnInterval
    have hrightac : AbsolutelyContinuousOnInterval (fun t : ℝ => 2 - (t - T)) T (T + 1) :=
      hright.contDiffOn.absolutelyContinuousOnInterval
    refine (hμac.congr ?_).trans (hrightac.congr ?_)
    · intro t ht
      rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
      exact (hθleft ht.2).symm
    · intro t ht
      rw [uIcc_of_le (by linarith : T ≤ T + 1)] at ht
      exact (hθright ht.1).symm
  have hEq : EqOn γ (rect ∘ θ) (uIcc (-T) (T + 1)) := by
    intro t ht
    rw [uIcc_of_le (by linarith : -T ≤ T + 1)] at ht
    by_cases htT : t ≤ T
    · change closedRight base T t = rectBoundary A B (θ t)
      rw [closedRight, ite_eq_left htT, hθleft htT]
      change rightTemplate c h t = _
      by_cases htl : t ≤ -1
      · rw [rightTemplate_of_le_neg_one c h htl, hμbottom htl,
          ← (periodic_rectBoundary A B).sub_eq (4 + rise (-t - 1) / d),
          show 4 + rise (-t - 1) / d - 4 = rise (-t - 1) / d by ring]
        have hI : rise (-t - 1) / d ∈ Icc 0 1 :=
          ⟨div_nonneg (rise_mem_Icc (by linarith)).1 hd.le,
            (div_le_one hd).mpr ((rise_mem_Icc (by linarith)).2.trans (by
              dsimp [T] at ht; linarith [ht.1]))⟩
        rw [rectBoundary_of_mem_Icc_zero_one hI]
        simp only [A, B, point_re, point_im]
        rw [show r - c = d from rfl, div_mul_cancel₀ _ hd.ne']
        rfl
      by_cases htr : 1 ≤ t
      · rw [rightTemplate_of_one_le c h htr, hμtop htr]
        have hy : rise (t - 1) / d ∈ Icc 0 1 :=
          ⟨div_nonneg (rise_mem_Icc (by linarith)).1 hd.le,
            (div_le_one hd).mpr ((rise_mem_Icc (by linarith)).2.trans (by
              dsimp [T] at htT; linarith))⟩
        have hI : 3 - rise (t - 1) / d ∈ Icc 2 3 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        rw [rectBoundary_of_mem_Icc_two_three hI]
        simp only [A, B, point_re, point_im]
        have hZ : r + (3 - rise (t - 1) / d - 2) * (c - r) = c + rise (t - 1) := by
          field_simp [hd.ne']; dsimp [d]; ring
        rw [hZ]
        rfl
      · have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [rightTemplate_of_mem_Icc c h ht', hμmiddle ht']
        have hI : 4 - Real.smoothTransition ((t + 1) / 2) ∈ Icc 3 4 :=
          ⟨by linarith [Real.smoothTransition.le_one ((t + 1) / 2)],
            by linarith [Real.smoothTransition.nonneg ((t + 1) / 2)]⟩
        rw [rectBoundary_of_mem_Icc_three_four hI]
        simp only [A, B, point_re, point_im]
        change point c _ = point c _
        congr 1
        ring
    · change closedRight base T t = rectBoundary A B (θ t)
      rw [closedRight, ite_eq_right htT, hθright (le_of_not_ge htT)]
      have hI : 2 - (t - T) ∈ Icc 1 2 := ⟨by linarith [ht.2], by linarith⟩
      rw [rectBoundary_of_mem_Icc_one_two hI, closeRight]
      obtain ⟨h₁, h₂⟩ := rightTemplate_endpoints (c := c) (h := h) (r := r) hr
      have hb₁ : base (-T) = point r (-h) := h₁
      have hb₂ : base T = point r h := h₂
      rw [hb₁, hb₂]
      apply Complex.ext <;> simp [A, B, add_re, add_im, Complex.real_smul, mul_re, mul_im] <;> ring
  obtain ⟨hrect, hw⟩ := windingNumber_rectBoundary_one_five hz'
  have havoid (a b : ℝ) : z ∉ rect '' uIcc a b := by
    rintro ⟨t, -, rfl⟩
    exact hz' (rectBoundary_mem_frontier _)
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    apply hz'
    change γ t ∈ frontier (Rectangle A B)
    rw [hEq ht]
    exact rectBoundary_mem_frontier (θ t)
  · change windingNumber γ (-T) (T + 1) z = _
    rw [windingNumber_congr_curve (hEq.mono uIoo_subset_uIcc_self)]
    exact (hrect.windingNumber_comp_of_antitoneOn hac (by linarith)
      (hanti.antitoneOn _) hθ₀ hθ₁ (havoid 1 5)).trans (congrArg Neg.neg hw)

/-- The sheared right template `H⁻¹ ∘ rightTemplate c h` of a separating shear is `C¹`. -/
private theorem contDiff_shearedRightTemplate {P : Set ℂ} (D : SeparatingShears P) :
    ContDiff ℝ 1 ((verticalShear D.verticalShift D.verticalShift_contDiff.continuous).symm ∘
      rightTemplate D.baseline D.height) := by
  have hRe : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have hIm : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  exact (contDiff_point hRe (hIm.sub (D.verticalShift_contDiff.comp hRe))).comp
    (contDiff_rightTemplate _ _)

/-- Far to the left, the sheared right template is the horizontal ray
`t ↦ -t + (c - 1) - i h`. -/
private theorem eventually_shearedRightTemplate_atBot {P : Set ℂ} (D : SeparatingShears P) :
    ∀ᶠ t : ℝ in atBot,
      ((verticalShear D.verticalShift D.verticalShift_contDiff.continuous).symm ∘
        rightTemplate D.baseline D.height) t =
        (-(t : ℂ) + (D.baseline - 1 : ℝ)) + (-D.height : ℝ) * I := by
  have htend : Tendsto (fun t : ℝ => -t + (D.baseline - 1)) atBot atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop
  filter_upwards [eventually_le_atBot (-2 : ℝ), htend.eventually D.verticalShift_tail]
    with t ht htD
  rw [Function.comp_apply, rightTemplate_of_le_neg_one _ _ (by linarith),
    rise_of_one_le (by linarith)]
  simp only [verticalShear_symm_apply, point_re, point_im]
  rw [show D.baseline + (-t - 1) = -t + (D.baseline - 1) by ring, htD]
  simp only [point, sub_zero, ofReal_add, ofReal_neg]

/-- Far to the right, the sheared right template is the horizontal ray
`t ↦ t + (c - 1) + i h`. -/
private theorem eventually_shearedRightTemplate_atTop {P : Set ℂ} (D : SeparatingShears P) :
    ∀ᶠ t : ℝ in atTop,
      ((verticalShear D.verticalShift D.verticalShift_contDiff.continuous).symm ∘
        rightTemplate D.baseline D.height) t =
        ((t : ℂ) + (D.baseline - 1 : ℝ)) + (D.height : ℂ) * I := by
  have htend : Tendsto (fun t : ℝ => t + (D.baseline - 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [eventually_ge_atTop (2 : ℝ), htend.eventually D.verticalShift_tail]
    with t ht htD
  rw [Function.comp_apply, rightTemplate_of_one_le _ _ (by linarith),
    rise_of_one_le (by linarith)]
  simp only [verticalShear_symm_apply, point_re, point_im]
  rw [show D.baseline + (t - 1) = t + (D.baseline - 1) by ring, htD]
  simp only [point, sub_zero, ofReal_add]

/-- On a vertical line `Re z = x ≥ c + 1` where the shear vanishes, the sheared right template
reaches `x - i h` at `t = -R` and `x + i h` at `t = R`, where `R = x - c + 1`. -/
private theorem shearedRightTemplate_endpoints {P : Set ℂ} (D : SeparatingShears P) {x : ℝ}
    (hX : 1 ≤ x - D.baseline) (hX₀ : D.verticalShift x = 0) :
    ((verticalShear D.verticalShift D.verticalShift_contDiff.continuous).symm ∘
        rightTemplate D.baseline D.height) (-(x - D.baseline + 1)) = point x (-D.height) ∧
      ((verticalShear D.verticalShift D.verticalShift_contDiff.continuous).symm ∘
        rightTemplate D.baseline D.height) (x - D.baseline + 1) = point x D.height := by
  obtain ⟨h₁, h₂⟩ := rightTemplate_endpoints (h := D.height) hX
  constructor
  · rw [Function.comp_apply, h₁]; simp [hX₀]
  · rw [Function.comp_apply, h₂]; simp [hX₀]

/-- The closed sheared right loop: on a vertical line `Re z = x ≥ c + 1` where the shear `H`
vanishes, the sheared right template over `[-R, R]`, `R = x - c + 1`, closed by the segment
between its endpoints, winds around `p` minus as often as the boundary of the rectangle
`[c, x] × [-h, h]` winds around `H p`, provided `H p` is off that boundary. -/
private theorem windingNumber_shearedRightTemplate_add_closeRight {P : Set ℂ}
    (D : SeparatingShears P) {x : ℝ} (hX : 1 ≤ x - D.baseline) (hX₀ : D.verticalShift x = 0)
    {p : ℂ} (hp : verticalShear D.verticalShift D.verticalShift_contDiff.continuous p ∉
      frontier (Rectangle (point D.baseline (-D.height)) (point x D.height))) :
    let H := verticalShear D.verticalShift D.verticalShift_contDiff.continuous
    let L := H.symm ∘ rightTemplate D.baseline D.height
    let R := x - D.baseline + 1
    windingNumber L (-R) R p + windingNumber (closeRight L R) 0 1 p =
      -windingNumber (rectBoundary (point D.baseline (-D.height)) (point x D.height)) 0 4
        (H p) := by
  intro H L R
  let L₀ := rightTemplate D.baseline D.height
  have hR : 0 ≤ R := by dsimp only [R]; linarith
  have hL₀ : ContDiff ℝ 1 L₀ := contDiff_rightTemplate _ _
  have hL : ContDiff ℝ 1 L := contDiff_shearedRightTemplate D
  have hBleft : L₀ (-R) = point x (-D.height) := (rightTemplate_endpoints hX).1
  have hBright : L₀ R = point x D.height := (rightTemplate_endpoints hX).2
  have hLleft : L (-R) = point x (-D.height) := (shearedRightTemplate_endpoints D hX hX₀).1
  have hLright : L R = point x D.height := (shearedRightTemplate_endpoints D hX hX₀).2
  let γ := closedRight L₀ R
  let Γ := closedRight L R
  have hclose : closeRight L R = closeRight L₀ R := by
    funext t
    rw [closeRight, closeRight, hLleft, hLright, hBleft, hBright]
  have hcloseRe (t : ℝ) : (closeRight L₀ R t).re = x := by
    rw [closeRight, hBleft, hBright]
    simp only [Complex.real_smul, add_re, mul_re, ofReal_re, point_re, ofReal_im, zero_mul,
      sub_zero]
    ring
  have hΓ : Γ = H.symm ∘ γ := by
    funext t
    by_cases ht : t ≤ R
    · simp [Γ, γ, closedRight, ht, L, L₀]
    · simp only [Γ, γ, closedRight, ht, ite_false, Function.comp_apply, hclose, H,
        verticalShear_symm_apply]
      have hy : D.verticalShift (closeRight L₀ R (t - R)).re = 0 := by rw [hcloseRe, hX₀]
      rw [hy, sub_zero, point_re_im]
  have hγac : AbsolutelyContinuousOnInterval γ (-R) (R + 1) :=
    absolutelyContinuous_closedRight hR hL₀.contDiffOn.absolutelyContinuousOnInterval
  have hΓac : AbsolutelyContinuousOnInterval Γ (-R) (R + 1) :=
    absolutelyContinuous_closedRight hR hL.contDiffOn.absolutelyContinuousOnInterval
  obtain ⟨h₀, hv⟩ := windingNumber_closedRight_rightTemplate hX hp
  have h₀' : H p ∉ γ '' uIcc (-R) (R + 1) := h₀
  have hz : p ∉ Γ '' uIcc (-R) (R + 1) := by
    rintro ⟨t, ht, he⟩
    apply h₀'
    rw [hΓ] at he
    exact ⟨t, ht, by
      simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using congrArg H he⟩
  rw [← windingNumber_closedRight_eq_add hR hL.contDiffOn.absolutelyContinuousOnInterval hz]
  have hW := windingNumber_verticalShear_symm D.verticalShift D.verticalShift_contDiff p hγac
    (closedRight_closed _ hR) (hΓ ▸ hΓac) h₀'
  rw [← hΓ] at hW
  exact hW.trans hv

/-- The closed sheared right loop does not wind around a point `p` whose shear image `H p` lies
outside the rectangle `[c, x] × [-h, h]`. -/
private theorem windingNumber_shearedRightTemplate_add_closeRight_eq_zero {P : Set ℂ}
    (D : SeparatingShears P) {x : ℝ} (hX : 1 ≤ x - D.baseline) (hX₀ : D.verticalShift x = 0)
    {p : ℂ}
    (hp : let H := verticalShear D.verticalShift D.verticalShift_contDiff.continuous
      (H p).re < D.baseline ∨ x < (H p).re ∨ D.height < |(H p).im|) :
    let H := verticalShear D.verticalShift D.verticalShift_contDiff.continuous
    let L := H.symm ∘ rightTemplate D.baseline D.height
    let R := x - D.baseline + 1
    windingNumber L (-R) R p + windingNumber (closeRight L R) 0 1 p = 0 := by
  intro H L R
  have hh := D.height_pos
  have hBox : Rectangle (point D.baseline (-D.height)) (point x D.height) =
      {z : ℂ | D.baseline ≤ z.re ∧ z.re ≤ x ∧ |z.im| ≤ D.height} := by
    ext z
    simp only [Rectangle, point_re, point_im, mem_reProdIm, abs_le, mem_ofPred_eq,
      uIcc_of_le (by linarith : D.baseline ≤ x), uIcc_of_le (by linarith : -D.height ≤ D.height),
      mem_Icc]
    tauto
  have hout : H p ∉ Rectangle (point D.baseline (-D.height)) (point x D.height) := by
    rw [hBox]
    rintro ⟨h₁, h₂, h₃⟩
    rcases hp with h | h | h <;> linarith
  have hfr : H p ∉ frontier (Rectangle (point D.baseline (-D.height)) (point x D.height)) :=
    fun hmem => hout ((isClosed_rectangle _ _).frontier_subset hmem)
  exact (windingNumber_shearedRightTemplate_add_closeRight D hX hX₀ hfr).trans
    (by rw [windingNumber_rectBoundary_eq_zero hout, neg_zero])

/-- The closed sheared right loop through `Re z = N + 1/2` winds once clockwise around each of
`0, …, N` and not around the larger nonnegative integers. -/
private theorem windingNumber_shearedRightTemplate_add_closeRight_natCast {P : Set ℂ}
    (D : SeparatingShears P) {N : ℕ} (hX : 1 ≤ (N + 1 / 2 : ℝ) - D.baseline)
    (hX₀ : D.verticalShift (N + 1 / 2) = 0) (n : ℕ) :
    let H := verticalShear D.verticalShift D.verticalShift_contDiff.continuous
    let L := H.symm ∘ rightTemplate D.baseline D.height
    let R := (N + 1 / 2 : ℝ) - D.baseline + 1
    windingNumber L (-R) R (n : ℂ) + windingNumber (closeRight L R) 0 1 n =
      if n ≤ N then -1 else 0 := by
  intro H L R
  have hc := D.baseline_neg
  have hh := D.height_pos
  have hH : H (n : ℂ) = n := by
    rw [show H (n : ℂ) = point (n : ℂ).re ((n : ℂ).im + D.verticalShift (n : ℂ).re) from rfl,
      Complex.natCast_re, D.verticalShift_natCast n, add_zero, ← Complex.natCast_re, point_re_im]
  by_cases hn : n ≤ N
  · have hnx : (n : ℝ) < N + 1 / 2 := by linarith [(by exact_mod_cast hn : (n : ℝ) ≤ N)]
    have hint : H (n : ℂ) ∈ Ioo (point D.baseline (-D.height)).re (point (N + 1 / 2) D.height).re
        ×ℂ Ioo (point D.baseline (-D.height)).im (point (N + 1 / 2) D.height).im := by
      simp only [hH, mem_reProdIm, point_re, point_im, Complex.natCast_re,
        Complex.natCast_im, mem_Ioo]
      exact ⟨⟨hc.trans_le (Nat.cast_nonneg _), hnx⟩, by linarith, hh⟩
    have hfr : H (n : ℂ) ∉
        frontier (Rectangle (point D.baseline (-D.height)) (point (N + 1 / 2) D.height)) := by
      have hInterior : H (n : ℂ) ∈
          interior (Rectangle (point D.baseline (-D.height)) (point (N + 1 / 2) D.height)) := by
        rw [interior_rectangle (by simp; linarith) (by simp; linarith)]
        exact hint
      exact disjoint_left.1 disjoint_interior_frontier hInterior
    rw [ite_eq_left hn]
    exact (windingNumber_shearedRightTemplate_add_closeRight D hX hX₀ hfr).trans
      (by rw [windingNumber_rectBoundary_eq_one hint])
  · have hnx : (N + 1 / 2 : ℝ) < n := by
      have h : (N : ℝ) + 1 ≤ n := by exact_mod_cast (show N + 1 ≤ n by omega)
      linarith
    rw [ite_eq_right hn]
    exact windingNumber_shearedRightTemplate_add_closeRight_eq_zero D hX hX₀
      (Or.inr (Or.inl (by rwa [hH, Complex.natCast_re])))

set_option maxHeartbeats 1500000 in
private theorem exists_right_loop_of_shears {P : Set ℂ}
    (D : SeparatingShears P) : ∃ L : ℝ → ℂ,
    (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval L (-T) T) ∧
      SeparatesPoleSets L P {z | ∃ n : ℕ, z = n} ∧ HasHorizontalRightTails L ∧
      ∃ left right : ℕ → ℝ, Tendsto left atTop atBot ∧ Tendsto right atTop atTop ∧
        ∀ᶠ N in atTop,
          let close := fun t : ℝ => (1 - t) • L (right N) + t • L (left N)
          let winding := fun s : ℂ => windingNumber L (left N) (right N) s +
            windingNumber close 0 1 s
          (L (left N)).re = (N : ℝ) + 1 / 2 ∧ (L (right N)).re = (N : ℝ) + 1 / 2 ∧
            (∀ n : ℕ, winding n = if n ≤ N then -1 else 0) ∧
            ∀ z ∈ P, winding z = 0 := by
  let c := D.baseline
  let h := D.height
  have hc : c < 0 := D.baseline_neg
  have hh : 0 < h := D.height_pos
  let H := verticalShear D.verticalShift D.verticalShift_contDiff.continuous
  let L := H.symm ∘ rightTemplate c h
  have hL : ContDiff ℝ 1 L := contDiff_shearedRightTemplate D
  let r (n : ℕ) : ℝ := n + 1 / 2
  let T (n : ℕ) : ℝ := r n - c + 1
  have hRt : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hTt : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_right _ (-c) hRt)
  refine ⟨L, (fun _ _ => hL.contDiffOn.absolutelyContinuousOnInterval),
    rightTemplate_separation D, ⟨c - 1, c - 1, -h, h, by linarith,
      eventually_shearedRightTemplate_atBot D, eventually_shearedRightTemplate_atTop D⟩,
    (fun n => -T n), T, tendsto_neg_atTop_atBot.comp hTt, hTt, ?_⟩
  filter_upwards [hRt.eventually D.verticalShift_tail, hRt.eventually (eventually_ge_atTop (c + 1))]
    with N hX₀ hRN
  have hX : 1 ≤ r N - c := by linarith
  have hLleft : L (-T N) = point (r N) (-h) := (shearedRightTemplate_endpoints D hX hX₀).1
  have hLright : L (T N) = point (r N) h := (shearedRightTemplate_endpoints D hX hX₀).2
  dsimp only
  refine ⟨?_, ?_, windingNumber_shearedRightTemplate_add_closeRight_natCast D hX hX₀, ?_⟩
  · rw [hLleft, point_re]
  · rw [hLright, point_re]
  · intro z hz
    refine windingNumber_shearedRightTemplate_add_closeRight_eq_zero D hX hX₀ ?_
    have hP : (H z).re < c ∨ h < |(H z).im| := by
      simpa only [H, verticalShear_apply, point_re, point_im] using D.outside_strip z hz
    exact hP.elim Or.inl (fun h => Or.inr (Or.inr h))

/-- A pole set bounded on the right, with finitely many imaginary parts and finitely many real
poles above `-1`, admits both an upward contour and a right loop separating it from the
nonnegative integers, provided the two families are disjoint. The right loop closes at
`Re z = N + 1/2` and winds clockwise around exactly `0,…,N`. -/
theorem exists_upward_and_right_loop_separating_natCast
    (P : Set ℂ) (hRe : ∃ R : ℝ, ∀ z ∈ P, z.re < R)
    (hRows : (Complex.im '' P).Finite) (hReal : {x : ℝ | -1 ≤ x ∧ (x : ℂ) ∈ P}.Finite)
    (hNat : ∀ n : ℕ, (n : ℂ) ∉ P) :
    (∃ L : ℝ → ℂ, (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval L (-T) T) ∧
      SeparatesPoleSets L P {z | ∃ n : ℕ, z = n} ∧ HasVerticalTails L) ∧
    (∃ L : ℝ → ℂ, (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval L (-T) T) ∧
      SeparatesPoleSets L P {z | ∃ n : ℕ, z = n} ∧ HasHorizontalRightTails L ∧
      ∃ left right : ℕ → ℝ, Tendsto left atTop atBot ∧ Tendsto right atTop atTop ∧
        ∀ᶠ N in atTop,
          let close := fun t : ℝ => (1 - t) • L (right N) + t • L (left N)
          let winding := fun s : ℂ => windingNumber L (left N) (right N) s +
            windingNumber close 0 1 s
          (L (left N)).re = (N : ℝ) + 1 / 2 ∧ (L (right N)).re = (N : ℝ) + 1 / 2 ∧
            (∀ n : ℕ, winding n = if n ≤ N then -1 else 0) ∧
            ∀ z ∈ P, winding z = 0) := by
  obtain ⟨D⟩ := exists_separatingShears P hRe hRows hReal hNat
  exact ⟨exists_upward_of_shears D, exists_right_loop_of_shears D⟩

end Complex.IndentedContours
