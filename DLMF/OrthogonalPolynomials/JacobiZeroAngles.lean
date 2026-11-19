/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Classical
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMF.OrthogonalPolynomials.JacobiParameterZeros
import DLMFMathlib.Order.Set.NthLeast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Complete Jacobi zero-angle enumerations

For real parameters greater than `-1`, every Jacobi zero is the cosine of exactly one angle
in `(0,π)`. Reversing the complete real zero enumeration and applying arccos gives increasing
angles, with the exact zero-based count of all preceding angles. Stieltjes comparison of the
shifted zeros shows that the angles increase with the first Jacobi parameter.
The statements include degree zero, when all indexed assertions are vacuous.

## Main results

* `exists_strictMono_jacobi_zero_angles`: complete increasing arrays with exact rank.
* `lt_of_first_parameter_lt_of_jacobi_zero_angles`: first-parameter angle comparison.
-/

public noncomputable section

open Set

namespace DLMF.OrthogonalPolynomials

/-- For parameters greater than `-1`, all Jacobi zeros admit a complete increasing
angle enumeration in `(0,π)`, with the exact zero-based rank at every angle. -/
theorem exists_strictMono_jacobi_zero_angles {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) : ∃ θ : Fin n → ℝ, StrictMono θ ∧ (∀ i, θ i ∈ Ioo 0 Real.pi) ∧
      (∀ z : ℂ, jacobiPolynomialP α β n z = 0 ↔ ∃ i, z = (Real.cos (θ i) : ℂ)) ∧
      ∀ i, {t : ℝ | t ∈ Ioo 0 (θ i) ∧
        jacobiPolynomialP α β n (Real.cos t) = 0}.ncard = i.val := by
  obtain ⟨r, hr, hrange, hroots⟩ := jacobiPolynomialP_zeros_Ioo hα hβ n
  let θ : Fin n → ℝ := fun i => Real.arccos (r i.rev)
  have hθ : StrictMono θ := by
    intro i j hij
    exact Real.arccos_lt_arccos (hrange j.rev).1.le (hr (Fin.rev_lt_rev.mpr hij))
      (hrange i.rev).2.le
  have hθrange (i : Fin n) : θ i ∈ Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr (hrange i.rev).2, Real.arccos_lt_pi.mpr (hrange i.rev).1⟩
  have hcos (i : Fin n) : Real.cos (θ i) = r i.rev :=
    Real.cos_arccos (hrange i.rev).1.le (hrange i.rev).2.le
  have hroots' (z : ℂ) : jacobiPolynomialP α β n z = 0 ↔
      ∃ i, z = (Real.cos (θ i) : ℂ) := by
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := (hroots z).mp hz
      refine ⟨i.rev, ?_⟩
      rwa [hcos, Fin.rev_rev]
    · rintro ⟨i, hi⟩
      exact (hroots z).mpr ⟨i.rev, by rwa [hcos] at hi⟩
  have hcomplete : {t : ℝ | t ∈ Ioo 0 Real.pi ∧
      jacobiPolynomialP α β n (Real.cos t) = 0} = range θ := by
    ext t
    constructor
    · rintro ⟨ht, hzero⟩
      obtain ⟨i, hi⟩ := (hroots' (Real.cos t)).mp hzero
      have hti : t = θ i := Real.strictAntiOn_cos.injOn ⟨ht.1.le, ht.2.le⟩
        ⟨(hθrange i).1.le,(hθrange i).2.le⟩ (Complex.ofReal_injective hi)
      exact ⟨i, hti.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hθrange i,(hroots' (Real.cos (θ i))).mpr ⟨i, rfl⟩⟩
  refine ⟨θ, hθ, hθrange, hroots', fun i => ?_⟩
  have hset : {t : ℝ | t ∈ Ioo 0 (θ i) ∧
      jacobiPolynomialP α β n (Real.cos t) = 0} = range θ ∩ Iio (θ i) := by
    rw [← hcomplete]
    ext t
    constructor
    · rintro ⟨ht, hzero⟩
      exact ⟨⟨⟨ht.1, ht.2.trans (hθrange i).2⟩, hzero⟩, ht.2⟩
    · rintro ⟨⟨ht, hzero⟩, hlt⟩
      exact ⟨⟨ht.1, hlt⟩, hzero⟩
  have hIio : (Set.Iio i : Set (Fin n)) = (Finset.Iio i : Set (Fin n)) := by
    ext j
    simp only [Finset.mem_coe, Finset.mem_Iio, Set.mem_Iio]
  rw [hset, Set.ncard_def, hθ.encard_range_inter_Iio_eq, hIio,
    Set.encard_coe_eq_coe_finsetCard, Fin.card_Iio]
  simp

/-- Corresponding increasing Jacobi zero angles increase with the first parameter
throughout the full orthogonality range, with the second parameter fixed. -/
theorem lt_of_first_parameter_lt_of_jacobi_zero_angles
    {n : ℕ} {α₁ α₂ β : ℝ} (hα₁ : -1 < α₁) (hα : α₁ < α₂) (hβ : -1 < β)
    {θ φ : Fin n → ℝ} (hθ : StrictMono θ) (hφ : StrictMono φ)
    (hθmem : ∀ i, θ i ∈ Ioo 0 Real.pi) (hφmem : ∀ i, φ i ∈ Ioo 0 Real.pi)
    (hθroot : ∀ i, jacobiPolynomialP α₁ β n (Real.cos (θ i)) = 0)
    (hφroot : ∀ i, jacobiPolynomialP α₂ β n (Real.cos (φ i)) = 0) (i : Fin n) :
    θ i < φ i := by
  let x (i : Fin n) : ℝ := (1 - Real.cos (θ i)) / 2
  let y (i : Fin n) : ℝ := (1 - Real.cos (φ i)) / 2
  have hx : StrictMono x := by
    intro i j hij
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (hθmem i).1.le
      (hθmem j).2.le (hθ hij)
    dsimp only [x]
    linarith
  have hy : StrictMono y := by
    intro i j hij
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (hφmem i).1.le
      (hφmem j).2.le (hφ hij)
    dsimp only [y]
    linarith
  have hxroot (i : Fin n) : jacobiExtended α₁ β n (1 - 2 * (x i : ℂ)) = 0 := by
    rw [jacobiExtended_eq_jacobiPolynomialP (by simpa using hα₁)]
    have he : 1 - 2 * (x i : ℂ) = (Real.cos (θ i) : ℂ) := by
      dsimp only [x]
      push_cast
      ring
    rw [he]
    exact hθroot i
  have hyroot (i : Fin n) : jacobiExtended α₂ β n (1 - 2 * (y i : ℂ)) = 0 := by
    rw [jacobiExtended_eq_jacobiPolynomialP (by simpa using hα₁.trans hα)]
    have he : 1 - 2 * (y i : ℂ) = (Real.cos (φ i) : ℂ) := by
      dsimp only [y]
      push_cast
      ring
    rw [he]
    exact hφroot i
  have hxy := jacobiExtended_shifted_zero_lt_of_first_parameter_lt hα₁ hα hβ
    hx hy hxroot hyroot i
  have hcos : Real.cos (φ i) < Real.cos (θ i) := by
    dsimp only [x, y] at hxy
    linarith
  exact (Real.strictAntiOn_cos.lt_iff_gt
    ⟨(hφmem i).1.le,(hφmem i).2.le⟩ ⟨(hθmem i).1.le,(hθmem i).2.le⟩).mp hcos

end DLMF.OrthogonalPolynomials
