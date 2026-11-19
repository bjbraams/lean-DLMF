/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import DLMFMathlib.Analysis.Complex.LocallyUniformLogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Tactic

/-!
# Locally uniform trigonometric lattice expansions

Andrews, Askey and Roy, *Special Functions*, Theorem 1.2.2, pp. 9–11
(synopsis AAR-1.2.1–1.2.7). Mathlib supplies Euler's sine product and the
paired cotangent partial fractions pointwise. Locally uniform convergence of the
logarithmic derivatives gives the paired cotangent expansion; differentiation gives
the absolutely convergent squared-cosecant lattice identity. Reciprocal lattice powers
of degree at least two converge uniformly on every bounded set, including their
totalized values at the poles. The trigonometric evaluations exclude those poles.
-/

public noncomputable section

open Filter Finset
open scoped Topology

namespace Complex


/-- Reciprocal integer-lattice powers form a uniformly summable family on every bounded
set, including their totalized values at the poles. -/
theorem hasSumUniformlyOn_one_div_add_intCast_pow {k : ℕ} (hk : 2 ≤ k)
    {K : Set ℂ} (hK : Bornology.IsBounded K) :
    HasSumUniformlyOn (fun n : ℤ => fun z : ℂ => 1 / (z + n) ^ k)
      (fun z : ℂ => ∑' n : ℤ, 1 / (z + n) ^ k) K := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_pos_norm_le
  have hs : Summable (fun n : ℤ => (2 : ℝ) ^ k * ‖(n : ℂ)‖⁻¹ ^ k) := by
    have h := (EisensteinSeries.linear_right_summable (0 : ℂ) 1
      (k := (k : ℤ)) (by exact_mod_cast hk)).norm
    simpa only [mul_zero, zero_add, zpow_natCast, norm_inv, norm_pow, ← inv_pow] using!
      h.mul_left ((2 : ℝ) ^ k)
  apply HasSumUniformlyOn.of_norm_le_summable_eventually hs
  have hn := tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding
    (e := fun n : ℤ => (n : ℂ)) Complex.isClosedEmbedding_intCast
  filter_upwards [hn.eventually (eventually_ge_atTop (2 * R))] with n hnb z hz
  dsimp only [Function.comp_apply] at hnb
  have hn0 : 0 < ‖(n : ℂ)‖ := by linarith
  have hden : ‖(n : ℂ)‖ / 2 ≤ ‖z + n‖ := by
    have h := norm_sub_le (z + (n : ℂ)) z
    rw [add_sub_cancel_left] at h
    linarith [hR z hz]
  rw [norm_div, norm_one, norm_pow]
  calc
    _ ≤ 1 / (‖(n : ℂ)‖ / 2) ^ k := by
      gcongr
    _ = _ := by rw [div_pow, one_div, inv_div, div_eq_mul_inv, ← inv_pow]

/-- Symmetric integer-lattice reciprocal-power sums converge locally uniformly on the
whole plane with their totalized values at each pole. -/
theorem tendstoLocallyUniformly_sum_one_div_add_intCast_pow {k : ℕ} (hk : 2 ≤ k) :
    TendstoLocallyUniformly
      (fun (N : ℤ) (z : ℂ) => ∑ n ∈ Icc (-N) N, 1 / (z + n) ^ k)
      (fun z : ℂ => ∑' n : ℤ, 1 / (z + n) ^ k) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have h := hasSumUniformlyOn_one_div_add_intCast_pow hk hK.isBounded
  intro u hu
  exact (tendsto_Icc_neg_atTop_atTop (α := ℤ)).eventually
    ((hasSumUniformlyOn_iff_tendstoUniformlyOn.mp h) u hu)


/-- The paired cotangent tail converges locally uniformly off the integer lattice. -/
private theorem tendstoLocallyUniformlyOn_sum_cotTerm :
    TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ range N, cotTerm z n)
      (fun z : ℂ => (Real.pi : ℂ) * cot (Real.pi * z) - 1 / z)
      atTop integerComplement := by
  have hU : IsOpen integerComplement := isClosed_range_intCast.isOpen_compl
  have hP := HasProdLocallyUniformlyOn_euler_sin_prod.tendstoLocallyUniformlyOn_finsetRange
  have hPl := hP.mono (fun z hz => by simpa using integerComplement.ne_zero hz)
  have hL := hPl.logDeriv (Eventually.of_forall fun N => by fun_prop) hU
    (fun z hz => div_ne_zero (sin_pi_mul_ne_zero hz)
      (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (integerComplement.ne_zero hz)))
  have h0 := hL.congr_right (fun z hz => logDeriv_sin_div_eq_cot hz)
  apply h0.congr
  intro N z hz
  exact logDeriv_prod_sineTerm_eq_sum_cotTerm hz N

/-- The derivative of the complex cotangent away from its poles. -/
theorem hasDerivAt_cot {z : ℂ} (hz : sin z ≠ 0) :
    HasDerivAt cot (-(1 / sin z ^ 2)) z := by
  have h := (hasDerivAt_cos z).div (hasDerivAt_sin z) hz
  apply h.congr_deriv
  field_simp
  linear_combination -(sin_sq_add_cos_sq z)

/-- Differentiating a paired cotangent factor gives the negative paired reciprocal squares. -/
private theorem hasDerivAt_cotTerm {z : ℂ} (hz : z ∈ integerComplement) (n : ℕ) :
    HasDerivAt (fun w => cotTerm w n)
      (-(1 / (z - (n + 1)) ^ 2 + 1 / (z + (n + 1)) ^ 2)) z := by
  have hp : z + (n + 1 : ℂ) ≠ 0 := by
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using
      integerComplement_add_ne_zero hz ((n : ℤ) + 1)
  have hm : z - (n + 1 : ℂ) ≠ 0 := by
    simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, sub_eq_add_neg] using
      integerComplement_add_ne_zero hz (-((n : ℤ) + 1))
  have h := (((hasDerivAt_id z).sub_const (n + 1 : ℂ)).inv hm).add
    (((hasDerivAt_id z).add_const (n + 1 : ℂ)).inv hp)
  convert! h using 1
  · funext w
    simp only [cotTerm, Pi.add_apply, Pi.inv_apply, id_eq, one_div]
  · simp only [id_eq, one_div]
    ring

/-- The derivative of the cotangent tail has its reciprocal-square normalization. -/
private theorem hasDerivAt_cotangent_tail {z : ℂ} (hz : z ∈ integerComplement) :
    HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * cot (Real.pi * w) - 1 / w)
      (-((Real.pi : ℂ) ^ 2 / sin (Real.pi * z) ^ 2) + 1 / z ^ 2) z := by
  have h0 := (hasDerivAt_cot (sin_pi_mul_ne_zero hz)).comp z
    ((hasDerivAt_id z).const_mul (Real.pi : ℂ))
  have h := (h0.const_mul (Real.pi : ℂ)).sub
    ((hasDerivAt_id z).inv (integerComplement.ne_zero hz))
  convert! h using 1
  · funext w
    simp only [Pi.sub_apply, Pi.inv_apply, Function.comp_apply, id_eq, one_div]
  · simp only [id_eq, one_div]
    ring

/-- The derivative of each finite paired cotangent sum is the negative square sum. -/
private theorem hasDerivAt_sum_cotTerm {z : ℂ} (hz : z ∈ integerComplement) (N : ℕ) :
    HasDerivAt (fun w : ℂ => ∑ n ∈ range N, cotTerm w n)
      (-(∑ n ∈ range N, (1 / (z - (n + 1)) ^ 2 + 1 / (z + (n + 1)) ^ 2))) z := by
  simpa only [← Finset.sum_neg_distrib, Finset.sum_fn] using!
    HasDerivAt.sum (fun n (_ : n ∈ range N) => hasDerivAt_cotTerm hz n)

/-- Euler's sine product converges locally uniformly on the entire plane.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.2.2
(synopsis AAR-1.2.1–1.2.7). The prefactor retains the value at zero. -/
theorem tendstoLocallyUniformly_euler_sin_prod :
    TendstoLocallyUniformly
      (fun N (z : ℂ) => (Real.pi : ℂ) * z *
        ∏ n ∈ range N, (1 - z ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2))
      (fun z : ℂ => sin (Real.pi * z)) atTop := by
  have hP : TendstoLocallyUniformly
      (fun N : ℕ => fun z : ℂ => ∏ n ∈ range N, (1 + sineTerm z n))
      (fun z : ℂ => ∏' n : ℕ, (1 + sineTerm z n)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    exact (multipliableUniformlyOn_euler_sin_prod_on_compact hK).hasProdUniformlyOn
      |>.tendstoUniformlyOn_finsetRange
  have hc : Continuous (fun z : ℂ => ∏' n : ℕ, (1 + sineTerm z n)) :=
    hP.continuous (Eventually.of_forall fun N => by unfold sineTerm; fun_prop).frequently
  have hC : TendstoLocallyUniformly (fun _ : ℕ => fun z : ℂ => (Real.pi : ℂ) * z)
      (fun z : ℂ => (Real.pi : ℂ) * z) atTop := by
    intro u hu x
    exact ⟨Set.univ, Filter.univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  have h := hC.mul₀ hP (by fun_prop) hc
  have h' : TendstoLocallyUniformly
      (fun N (z : ℂ) => (Real.pi : ℂ) * z *
        ∏ n ∈ range N, (1 - z ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2))
      (fun z : ℂ => (Real.pi : ℂ) * z * ∏' n : ℕ, (1 + sineTerm z n)) atTop := by
    simpa only [Pi.mul_def, sineTerm, neg_div, ← sub_eq_add_neg, Nat.cast_add,
      Nat.cast_one] using! h
  apply h'.congr_right
  intro z
  apply tendsto_nhds_unique (h'.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ z))
  simpa only [Nat.cast_add, Nat.cast_one] using! Complex.tendsto_euler_sin_prod z


/-- The paired cotangent expansion converges locally uniformly off the integer lattice.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.2.2
(synopsis AAR-1.2.1–1.2.7). The displayed symmetric pairing is part of the statement. -/
theorem tendstoLocallyUniformlyOn_cot_series :
    TendstoLocallyUniformlyOn
      (fun N (z : ℂ) => z⁻¹ +
        ∑ n ∈ range N, 2 * z / (z ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2))
      (fun z : ℂ => (Real.pi : ℂ) * cot (Real.pi * z)) atTop integerComplement := by
  have hS := tendstoLocallyUniformlyOn_sum_cotTerm
  have hC : TendstoLocallyUniformlyOn (fun _ : ℕ => fun z : ℂ => z⁻¹)
      (fun z : ℂ => z⁻¹) atTop integerComplement := by
    intro u hu x _
    exact ⟨Set.univ, Filter.univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  have h := hC.add hS
  have hfin := h.congr_right (g := fun z : ℂ => (Real.pi : ℂ) * cot (Real.pi * z))
    (fun z _ => by dsimp only [Pi.add_apply]; rw [one_div]; ring)
  apply hfin.congr
  intro N z hz
  simp only [Pi.add_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [cotTerm_identity hz n]
  have he : (z + (n + 1)) * (z - (n + 1)) = z ^ 2 - (n + 1) ^ 2 := by ring
  rw [he]
  push_cast
  ring


set_option maxHeartbeats 800000 in
/-- The reciprocal-square lattice expansion of the squared cosecant is absolute.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.2.2
(synopsis AAR-1.2.1–1.2.7). No choice of ordering is needed for this series. -/
theorem hasSum_one_div_add_intCast_sq {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (fun n : ℤ => 1 / (z + n) ^ 2)
      ((Real.pi : ℂ) ^ 2 / sin (Real.pi * z) ^ 2) := by
  have hs : Summable (fun n : ℤ => 1 / (z + n) ^ 2) := by
    simpa only [Int.cast_one, one_mul, zpow_ofNat, one_div] using!
      EisensteinSeries.linear_right_summable z 1 (k := 2) (by norm_num)
  have hpi : Function.Injective (fun n : ℕ => (n : ℤ) + 1) := by
    intro m n h
    have h' : (m : ℤ) + 1 = (n : ℤ) + 1 := h
    exact_mod_cast add_right_cancel h'
  have hni : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) :=
    neg_injective.comp hpi
  have hpc := hs.comp_injective hpi
  have hnc := hs.comp_injective hni
  have hp : Summable (fun n : ℕ => 1 / (z + (n + 1)) ^ 2) := by
    simpa only [Function.comp_def, Int.cast_add, Int.cast_natCast, Int.cast_one] using! hpc
  have hn : Summable (fun n : ℕ => 1 / (z - (n + 1)) ^ 2) := by
    simpa only [Function.comp_def, Int.cast_neg, Int.cast_add, Int.cast_natCast,
      Int.cast_one, sub_eq_add_neg] using! hnc
  have hU : IsOpen integerComplement := isClosed_range_intCast.isOpen_compl
  have hhol : ∀ᶠ N : ℕ in atTop, DifferentiableOn ℂ
      (fun w => ∑ n ∈ range N, cotTerm w n) integerComplement :=
    Eventually.of_forall fun N w hw =>
      (hasDerivAt_sum_cotTerm hw N).differentiableAt.differentiableWithinAt
  have hd := (tendstoLocallyUniformlyOn_sum_cotTerm.deriv hhol hU).tendsto_at hz
  have hdN (N : ℕ) : deriv (fun w : ℂ => ∑ n ∈ range N, cotTerm w n) z =
      -(∑ n ∈ range N, (1 / (z - (n + 1)) ^ 2 + 1 / (z + (n + 1)) ^ 2)) :=
    (hasDerivAt_sum_cotTerm hz N).deriv
  have hlim : Tendsto (fun N : ℕ =>
      -(∑ n ∈ range N, (1 / (z - (n + 1)) ^ 2 + 1 / (z + (n + 1)) ^ 2))) atTop
      (𝓝 (-((Real.pi : ℂ) ^ 2 / sin (Real.pi * z) ^ 2) + 1 / z ^ 2)) := by
    simpa only [Function.comp_apply, hdN, (hasDerivAt_cotangent_tail hz).deriv] using! hd
  have hv := tendsto_nhds_unique hlim ((hn.add hp).hasSum.tendsto_sum_nat.neg)
  have hpair : (∑' n : ℕ, (1 / (z - (n + 1)) ^ 2 + 1 / (z + (n + 1)) ^ 2)) =
      (Real.pi : ℂ) ^ 2 / sin (Real.pi * z) ^ 2 - 1 / z ^ 2 := by
    linear_combination hv
  have hwhole := tsum_of_add_one_of_neg_add_one
    (f := fun n : ℤ => 1 / (z + n) ^ 2) hpc hnc
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg, Int.cast_zero,
    add_zero] at hwhole
  have hpairs := (hn.tsum_add hp).symm.trans hpair
  have hvalue : (∑' n : ℤ, 1 / (z + n) ^ 2) =
      (Real.pi : ℂ) ^ 2 / sin (Real.pi * z) ^ 2 := by
    linear_combination hwhole + hpairs
  exact hvalue ▸ hs.hasSum


/-- Symmetric square-lattice partial sums converge locally uniformly off the poles.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.2.2
(synopsis AAR-1.2.1–1.2.7). -/
theorem tendstoLocallyUniformlyOn_one_div_add_intCast_sq :
    TendstoLocallyUniformlyOn
      (fun N (z : ℂ) => ∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), 1 / (z + n) ^ 2)
      (fun z : ℂ => (Real.pi : ℂ) ^ 2 / sin (Real.pi * z) ^ 2)
      atTop integerComplement := by
  have h : TendstoLocallyUniformlyOn
      (fun N (z : ℂ) => ∑ n ∈ Icc (-(N : ℤ)) N, 1 / (z + n) ^ 2)
      (fun z : ℂ => ∑' n : ℤ, 1 / (z + n) ^ 2) atTop integerComplement :=
    (tendstoLocallyUniformly_sum_one_div_add_intCast_pow (by norm_num : 2 ≤ (2 : ℕ)))
      |>.tendstoLocallyUniformlyOn
  exact h.congr_right (fun z hz => (hasSum_one_div_add_intCast_sq hz).tsum_eq)

end Complex
