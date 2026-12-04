/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
import DLMF.Heun.Fuchsian.Equilibrium
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrability and positivity of the Stieltjes weight

The one-dimensional factors are integrable at their endpoints by positivity of the
exponents. Fubini's theorem and compactness of the closed box then give integrability
against every continuous function of the coordinates.
-/

public noncomputable section

open Set MeasureTheory

namespace DLMF.Heun

/-- A product of Stieltjes factors over a compact interval with at most one singular
endpoint. -/
private theorem integrableOn_stieltjesWeight_one_endpoint {M : ℕ} (a γ : Fin M → ℝ)
    (hγ : ∀ i, 0 < γ i) (i : Fin M) {l r : ℝ} (hlr : l ≤ r)
    (hi : a i = l ∨ a i = r) (ha : ∀ j, j ≠ i → a j ∉ Icc l r) :
    IntegrableOn (fun x : ℝ => ∏ j, |x - a j| ^ (γ j - 1)) (Icc l r) := by
  classical
  have hp : -1 < γ i - 1 := by linarith [hγ i]
  have hs : IntegrableOn (fun x : ℝ => |x - a i| ^ (γ i - 1)) (Icc l r) := by
    rcases hi with hi | hi
    · have hI : IntervalIntegrable (fun x : ℝ => (x - l) ^ (γ i - 1)) volume l r := by
        simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r - l)
          hp).comp_sub_right l
      refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mp hI).congr_fun
        ?_ measurableSet_Icc
      intro x hx
      simp [hi, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    · have hI : IntervalIntegrable (fun x : ℝ => (r - x) ^ (γ i - 1)) volume l r := by
        simpa using (intervalIntegral.intervalIntegrable_rpow' (a := r - l) (b := 0)
          hp).comp_sub_left r
      refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mp hI).congr_fun
        ?_ measurableSet_Icc
      intro x hx
      simp [hi, abs_of_nonpos (sub_nonpos.mpr hx.2)]
  have hc : ContinuousOn (fun x : ℝ => ∏ j ∈ Finset.univ.erase i, |x - a j| ^ (γ j - 1))
      (Icc l r) := by
    refine continuousOn_finsetProd _ fun j hj => ?_
    refine (continuous_id.sub continuous_const).abs.continuousOn.rpow_const (fun x hx => .inl ?_)
    refine abs_ne_zero.mpr (sub_ne_zero.mpr (fun h => ha j (Finset.ne_of_mem_erase hj) ?_))
    change x = a j at h
    exact h ▸ hx
  convert hs.mul_continuousOn hc isCompact_Icc using 1
  funext x
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

/-- The factor in one coordinate is integrable on its open gap. -/
theorem integrableOn_stieltjesWeight_factor {N : ℕ} {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (hγ : ∀ i, 0 < γ i) (j : Fin N) :
    IntegrableOn (fun x : ℝ => ∏ i, |x - a i| ^ (γ i - 1)) (Ioo (a j.castSucc) (a j.succ)) := by
  let l := a j.castSucc
  let r := a j.succ
  let m := (l + r) / 2
  have hlr : l < r := ha Fin.castSucc_lt_succ
  have hlm : l < m := by dsimp [m]; linarith
  have hmr : m < r := by dsimp [m]; linarith
  have hpos (i : Fin (N + 1)) (hi : j.castSucc < i) : j.succ ≤ i :=
    Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hi))
  have hleft := integrableOn_stieltjesWeight_one_endpoint a γ hγ j.castSucc hlm.le
    (.inl rfl) (fun i hi hx => by
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact (ha hlt).not_ge hx.1
      · exact hmr.not_ge ((ha.monotone (hpos i hgt)).trans hx.2))
  have hright := integrableOn_stieltjesWeight_one_endpoint a γ hγ j.succ hmr.le
    (.inr rfl) (fun i hi hx => by
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have : i ≤ j.castSucc := Fin.le_def.mpr (Nat.le_of_lt_succ (Fin.lt_def.mp hlt))
        exact hlm.not_ge (hx.1.trans (ha.monotone this))
      · exact (ha hgt).not_ge hx.2)
  exact (hleft.union hright).mono_set (fun x hx =>
    (le_total x m).elim (fun h => Or.inl ⟨hx.1.le, h⟩) (fun h => Or.inr ⟨h, hx.2.le⟩))

/-- The Stieltjes box is open. -/
theorem isOpen_stieltjesBox {N : ℕ} (a : Fin (N + 1) → ℝ) : IsOpen (stieltjesBox a) :=
  isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

/-- The Stieltjes weight is continuous on the open box. -/
theorem continuousOn_stieltjesWeight {N : ℕ} {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a) :
    ContinuousOn (stieltjesWeight a γ) (stieltjesBox a) := by
  unfold stieltjesWeight
  apply ContinuousOn.mul
  · refine continuousOn_finsetProd _ fun j _ => continuousOn_finsetProd _ fun k _ => ?_
    refine ((continuous_apply j).sub continuous_const).abs.continuousOn.rpow_const
      (fun x hx => .inl ?_)
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (stieltjes_mem_Ioo_ne ha (hx j (mem_univ j)) k))
  · exact continuousOn_finsetProd _ fun j _ => continuousOn_finsetProd _ fun k _ =>
      ((continuous_apply k).sub (continuous_apply j)).continuousOn

/-- The Stieltjes weight is strictly positive in the open box. -/
theorem stieltjesWeight_pos {N : ℕ} {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a)
    {z : Fin N → ℝ} (hz : z ∈ stieltjesBox a) : 0 < stieltjesWeight a γ z := by
  unfold stieltjesWeight
  apply mul_pos
  · exact Finset.prod_pos fun j _ => Finset.prod_pos fun k _ =>
      Real.rpow_pos_of_pos
        (abs_pos.mpr (sub_ne_zero.mpr (stieltjes_mem_Ioo_ne ha (hz j (mem_univ j)) k))) _
  · refine Finset.prod_pos fun j _ => Finset.prod_pos fun k hk => sub_pos.mpr ?_
    have hjk : j < k := (Finset.mem_filter.mp hk).2
    have h : j.succ ≤ k.castSucc := Fin.le_def.mpr (Fin.lt_def.mp hjk)
    exact (hz j (mem_univ j)).2.trans ((ha.monotone h).trans_lt (hz k (mem_univ k)).1)

/-- A continuous real multiplier is integrable against the Stieltjes weight on the box. -/
theorem integrableOn_mul_stieltjesWeight {N : ℕ} {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (hγ : ∀ k, 0 < γ k) {F : (Fin N → ℝ) → ℝ} (hF : Continuous F) :
    IntegrableOn (fun z => F z * stieltjesWeight a γ z) (stieltjesBox a) := by
  let K := Set.univ.pi (fun j : Fin N => Icc (a j.castSucc) (a j.succ))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hboxK : stieltjesBox a ⊆ K := fun _ hz j hj => Ioo_subset_Icc_self (hz j hj)
  let w (x : ℝ) : ℝ := ∏ k, |x - a k| ^ (γ k - 1)
  have hw : IntegrableOn (fun z : Fin N → ℝ => ∏ j, w (z j)) (stieltjesBox a) := by
    change Integrable _ ((volume : Measure (Fin N → ℝ)).restrict _)
    rw [volume_pi, stieltjesBox, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (f := fun _ => w)
      (fun j => integrableOn_stieltjesWeight_factor ha hγ j)
  let V (z : Fin N → ℝ) := ∏ j, ∏ k ∈ Finset.univ.filter (fun k => j < k), (z k - z j)
  have hV : Continuous V :=
    continuous_finsetProd _ (fun j _ => continuous_finsetProd _ fun k _ =>
      (continuous_apply k).sub (continuous_apply j))
  have h := IntegrableOn.continuousOn_mul_of_subset (hF.mul hV).continuousOn hw hK
    (isOpen_stieltjesBox a).measurableSet hboxK
  convert h using 1
  funext z
  simp only [V, w, stieltjesWeight, Pi.mul_apply]
  ring

/-- A continuous complex multiplier is integrable against the Stieltjes weight. -/
theorem integrableOn_mul_stieltjesWeight_complex {N : ℕ} {a γ : Fin (N + 1) → ℝ}
    (ha : StrictMono a) (hγ : ∀ k, 0 < γ k) {F : (Fin N → ℝ) → ℂ} (hF : Continuous F) :
    IntegrableOn (fun z => F z * (stieltjesWeight a γ z : ℂ)) (stieltjesBox a) := by
  have hbox := (isOpen_stieltjesBox a).measurableSet
  have hw : ContinuousOn (fun z => (stieltjesWeight a γ z : ℂ)) (stieltjesBox a) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_stieltjesWeight ha)
  refine (integrableOn_mul_stieltjesWeight ha hγ hF.norm).mono'
    ((hF.continuousOn.mul hw).aestronglyMeasurable hbox) ?_
  filter_upwards [ae_restrict_mem hbox] with z hz
  simp only [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (stieltjesWeight_pos ha hz).le, le_rfl]

end DLMF.Heun
