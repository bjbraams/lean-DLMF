/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Bounded weights times principal power kernels on a half-line

If `z` lies in the principal slit plane and `Re s < -1`, multiplication by
`(t + z)^s` makes every essentially bounded, almost-everywhere strongly measurable weight
on `(0, ∞)`
integrable. The target is an arbitrary complex normed space, without completeness.

The proof uses TauCeti's locally uniform slit-plane power bound
`exists_mem_nhds_norm_ofReal_add_cpow_le_mul_one_add_rpow` and Mathlib's integrability
criterion for powers on a half-line. Complex powers retain their principal branch.
The same kernel has the exact integral `-z^(s + 1)/(s + 1)` when `Re s < -1`.

`Complex.tendsto_ofReal_add_cpow_atTop` allows every complex translate and every exponent
with negative real part. Its norm-growth argument extends TauCeti's real-exponent theorem
`Complex.tendsto_ofReal_add_cpow_neg`; the angular factor is bounded using Mathlib's
`Complex.abs_arg_le_pi`.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology

namespace Complex

/-- A principal shifted power tends to zero along the positive real axis whenever
the exponent has negative real part, for every complex translate. -/
theorem tendsto_ofReal_add_cpow_atTop (z : ℂ) {s : ℂ} (hs : s.re < 0) :
    Tendsto (fun t : ℝ => ((t : ℂ) + z) ^ s) atTop (𝓝 0) := by
  -- Extend the norm-growth argument of TauCeti's real-exponent decay theorem.
  have hnorm : Tendsto (fun t : ℝ => ‖(t : ℂ) + z‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h := norm_add_le ((t : ℂ) + z) (-z)
    rw [add_neg_cancel_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht] at h
    simp only [id]
    linarith
  have hdecay := ((tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp hnorm).mul_const
    (Real.exp (Real.pi * |s.im|))
  have hexp (w : ℂ) : (Real.exp (arg w * s.im))⁻¹ ≤ Real.exp (Real.pi * |s.im|) := by
    have ha : |arg w * s.im| ≤ Real.pi * |s.im| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_arg_le_pi w) (abs_nonneg _)
    have hn : -(arg w * s.im) ≤ Real.pi * |s.im| := (neg_le_abs _).trans ha
    simpa only [Real.exp_neg] using Real.exp_le_exp.mpr hn
  apply squeeze_zero_norm' _ (by simpa only [neg_neg, zero_mul] using hdecay)
  apply Eventually.of_forall
  intro t
  calc
    _ ≤ ‖(t : ℂ) + z‖ ^ s.re / Real.exp (((t : ℂ) + z).arg * s.im) := norm_cpow_le _ _
    _ = ‖(t : ℂ) + z‖ ^ s.re * (Real.exp (((t : ℂ) + z).arg * s.im))⁻¹ :=
      div_eq_mul_inv _ _
    _ ≤ ‖(t : ℂ) + z‖ ^ s.re * Real.exp (Real.pi * |s.im|) :=
      mul_le_mul_of_nonneg_left
        (hexp _) (Real.rpow_nonneg (norm_nonneg _) _)

end Complex

namespace MeasureTheory

/-- An essentially bounded measurable weight times a principal shifted power is integrable on the
positive half-line when the real part of the exponent is less than `-1`. -/
theorem integrableOn_ofReal_add_cpow_smul_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {z s : ℂ} {M : ℝ}
    (hz : z ∈ slitPlane) (hs : s.re < -1)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M) :
    IntegrableOn (fun t : ℝ => ((t : ℂ) + z) ^ s • f t) (Ioi 0) := by
  obtain ⟨U, hU, _, C, hC, hb⟩ :=
    TauCeti.exists_mem_nhds_norm_ofReal_add_cpow_le_mul_one_add_rpow hz s
  have hzU : z ∈ U := mem_of_mem_nhds hU
  have hi : IntegrableOn (fun t : ℝ => (1 + t) ^ s.re) (Ioi 0) := by
    simpa only [add_comm] using integrableOn_add_rpow_Ioi_of_lt (m := 1) (c := 0) hs (by norm_num)
  have hc : ContinuousOn (fun t : ℝ => ((t : ℂ) + z) ^ s) (Ioi 0) :=
    TauCeti.continuousOn_ofReal_add_cpow (Or.inl hz) s
  refine (hi.const_mul (C * max M 0)).mono'
    ((hc.aestronglyMeasurable measurableSet_Ioi).smul hm) ?_
  filter_upwards [hM, ae_restrict_mem measurableSet_Ioi] with t hMt ht
  have ht0 : 0 < t := ht
  rw [norm_smul]
  calc
    _ ≤ (C * (1 + t) ^ s.re) * max M 0 :=
      mul_le_mul (hb z hzU t (le_of_lt ht)) (hMt.trans (le_max_left _ _))
        (norm_nonneg _) (by positivity)
    _ = C * max M 0 * (1 + t) ^ s.re := by ring

/-- The integral of a principal shifted power on the positive half-line, with the
translate in the principal slit plane and exponent of real part less than `-1`. -/
theorem integral_Ioi_ofReal_add_cpow {z s : ℂ} (hz : z ∈ slitPlane) (hs : s.re < -1) :
    (∫ t : ℝ in Ioi 0, ((t : ℂ) + z) ^ s) = -(z ^ (s + 1)) / (s + 1) := by
  have hs' : (s + 1).re < 0 := by simp only [add_re, one_re]; linarith
  have hs0 : s + 1 ≠ 0 := by
    intro he
    rw [he, zero_re] at hs'
    exact lt_irrefl 0 hs'
  have hi : IntegrableOn (fun t : ℝ => ((t : ℂ) + z) ^ s) (Ioi 0) := by
    have hi := integrableOn_ofReal_add_cpow_smul_of_bounded (f := fun _ : ℝ => (1 : ℂ))
      (M := 1) hz hs aestronglyMeasurable_const (ae_of_all _ (fun _ => by simp))
    simpa only [smul_eq_mul, mul_one] using hi
  have hd (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivAt (fun t : ℝ => ((t : ℂ) + z) ^ (s + 1) / (s + 1))
        (((t : ℂ) + z) ^ s) t := by
    have hd := (((hasDerivAt_id (t : ℂ)).add_const z).cpow_const (c := s + 1)
      (TauCeti.ofReal_add_mem_slitPlane hz ht)).comp_ofReal
    have he := hd.div_const (s + 1)
    simp only [id_eq, add_sub_cancel_right, mul_one] at he
    convert he using 1
    field_simp
  have hlim := (Complex.tendsto_ofReal_add_cpow_atTop z hs').div_const (s + 1)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hlim
  simpa only [ofReal_zero, zero_add, zero_div, zero_sub, neg_div] using he

/-- A natural-power reciprocal kernel has integral `1/((p - 1) z^(p - 1))` on the
positive half-line when `p ≥ 2` and `z` lies in the principal slit plane. -/
theorem integral_Ioi_one_div_ofReal_add_pow {p : ℕ} (hp : 2 ≤ p) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (∫ t : ℝ in Ioi 0, 1 / ((t : ℂ) + z) ^ p) =
      1 / (((p : ℂ) - 1) * z ^ (p - 1)) := by
  have hs : (-(p : ℂ)).re < -1 := by
    simp only [neg_re, natCast_re]
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have he := integral_Ioi_ofReal_add_cpow hz hs
  have hcast : -(p : ℂ) + 1 = -((p - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    ring
  simp only [hcast, cpow_neg, cpow_natCast] at he
  calc
    _ = -(z ^ (p - 1))⁻¹ / (-((p - 1 : ℕ) : ℂ)) := by
      simpa only [one_div] using he
    _ = _ := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast
      simp only [div_eq_mul_inv, inv_neg, mul_inv_rev]
      ring

end MeasureTheory
