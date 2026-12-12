/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
public import Mathlib.Analysis.Asymptotics.Defs
import all DLMF.Mathieu.LargeQEigenvalueCoefficients
import all DLMF.Mathieu.LargeQQuasimodes
import all DLMF.Mathieu.OscillatorLimit
import DLMFMathlib.Analysis.Distribution.SchwartzBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-`q` Mathieu eigenvalue asymptotics

In the coordinate `x = 2√h (π/2 - z)` the true scaled Mathieu mode obeys a regular
Sturm–Liouville equation on `[0, π√h]`. Composing the Hermite quasimode with
`ξ = 2√h sin(x/(2√h))` gives a uniform integrable residual. The Wronskian identity
pairs this residual with the true mode. The pairing tends to a nonzero Hermite norm, and
the far endpoint term is small by Schwartz decay. This gives both expansions in
DLMF 28.8.1.
-/

noncomputable section

open Set Filter ODE Polynomial Asymptotics MeasureTheory
open scoped Real Topology SchwartzMap

namespace DLMF.Mathieu.OscillatorExpansion

open OscillatorLimit

/-- The Hermite coordinate as a function of the linearly scaled angular coordinate. -/
private def coordinate (h x : ℝ) : ℝ :=
  2 * Real.sqrt h * Real.sin (x / (2 * Real.sqrt h))

/-- The first derivative of the Hermite coordinate. -/
private theorem hasDerivAt_coordinate {h : ℝ} (hh : 0 < h) (x : ℝ) :
    HasDerivAt (coordinate h) (Real.cos (x / (2 * Real.sqrt h))) x := by
  have H := (((hasDerivAt_id x).div_const (2 * Real.sqrt h)).sin).const_mul (2 * Real.sqrt h)
  apply H.congr_deriv
  simp only [id_eq]
  field_simp [Real.sqrt_ne_zero'.mpr hh]

/-- The derivative of the cosine appearing in the coordinate change. -/
private theorem hasDerivAt_coordinate_cos (h x : ℝ) :
    HasDerivAt (fun x => Real.cos (x / (2 * Real.sqrt h))) (-coordinate h x / (4 * h)) x := by
  by_cases hh : 0 < h
  · have H := ((hasDerivAt_id x).div_const (2 * Real.sqrt h)).cos
    apply H.congr_deriv
    simp only [coordinate, id_eq]
    field_simp [hh.ne', Real.sqrt_ne_zero'.mpr hh]
    rw [Real.sq_sqrt hh.le]
    ring1
  · have hz := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hh)
    simpa [coordinate, hz] using (hasDerivAt_const x (1 : ℝ))

/-- The scaled Mathieu potential is a square in the Hermite coordinate. -/
private theorem coordinate_potential {h : ℝ} (hh : 0 < h) (x : ℝ) :
    potential (inverseRadius h) x = coordinate h x ^ 2 / 4 := by
  rw [scaled_potential hh, coordinate, mul_pow, mul_pow, Real.sq_sqrt hh.le]
  ring1

/-- The square of the coordinate derivative is affine in the squared coordinate. -/
private theorem coordinate_cos_sq {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Real.cos (x / (2 * Real.sqrt h)) ^ 2 = 1 - h⁻¹ * coordinate h x ^ 2 / 4 := by
  rw [coordinate, mul_pow, mul_pow, Real.sq_sqrt hh.le]
  field_simp [hh.ne']
  nlinarith [Real.sin_sq_add_cos_sq (x / (2 * Real.sqrt h))]

/-- The midpoint maps to the origin of the Hermite coordinate. -/
@[simp] private theorem coordinate_zero (h : ℝ) : coordinate h 0 = 0 := by simp [coordinate]

/-- The coordinate and its derivative at the far endpoint. -/
private theorem coordinate_length {h : ℝ} (hh : 0 < h) :
    coordinate h (length h) = 2 * Real.sqrt h ∧ Real.cos (length h / (2 * Real.sqrt h)) = 0 := by
  have he : length h / (2 * Real.sqrt h) = π / 2 := by
    unfold length
    field_simp [Real.sqrt_ne_zero'.mpr hh]
  simp [coordinate, he]

/-- Comparison of the two scaled coordinates on the Mathieu interval. -/
private theorem coordinate_lower {h x : ℝ} (hh : 0 < h) (hx : x ∈ Icc 0 (length h)) :
    2 / π * x ≤ coordinate h x := by
  have hpos : 0 < 2 * Real.sqrt h := by positivity
  have hR : x / (2 * Real.sqrt h) ≤ π / 2 := by
    apply (div_le_iff₀ hpos).mpr
    rw [show π / 2 * (2 * Real.sqrt h) = length h by unfold length; ring1]
    exact hx.2
  have H := mul_le_mul_of_nonneg_left
    (Real.mul_le_sin (by exact div_nonneg hx.1 hpos.le) hR) hpos.le
  calc
    2 / π * x = 2 * Real.sqrt h * (2 / π * (x / (2 * Real.sqrt h))) := by
      field_simp [ne_of_gt hpos]
    _ ≤ coordinate h x := H

/-- For fixed scaled angle the Hermite coordinate tends to the same value. -/
private theorem tendsto_coordinate (x : ℝ) : Tendsto (fun h => coordinate h x) atTop (𝓝 x) := by
  have hl := tendsto_inverseRadius.mul_const (x / 2)
  have he : Tendsto (fun h => x * Real.sinc (inverseRadius h * (x / 2))) atTop (𝓝 x) := by
    simpa using ((Real.continuous_sinc.tendsto 0).comp (by simpa using hl)).const_mul x
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  by_cases hx : x = 0
  · simp [hx]
  rw [inverseRadius, show (Real.sqrt h)⁻¹ * (x / 2) = x / (2 * Real.sqrt h) by ring1,
    Real.sinc_of_ne_zero (div_ne_zero hx (by positivity : 0 < 2 * Real.sqrt h).ne'), coordinate]
  field_simp [hx, Real.sqrt_ne_zero'.mpr hh]

/-- The true Mathieu mode scaled to fixed initial data at the midpoint. -/
private def exactWave (sine : Bool) (m : ℕ) (h : ℝ) : ℝ → ℝ :=
  basic (leftDirichlet m) (parameter sine m h)

/-- The limiting initial-value solution at the unperturbed oscillator energy. -/
private def limitWave (m : ℕ) : ℝ → ℝ := basic (leftDirichlet m) (0, (m : ℝ) + 1 / 2)

/-- The coefficients of the scaled initial-value problem tend to those of the oscillator. -/
private theorem tendsto_parameter (sine : Bool) (m : ℕ) :
    Tendsto (parameter sine m) atTop (𝓝 (0, (m : ℝ) + 1 / 2)) :=
  tendsto_inverseRadius.prodMk_nhds (tendsto_energy sine m)

/-- Pointwise convergence of the normalized initial-value solutions. -/
private theorem tendsto_exactWave (sine : Bool) (m : ℕ) (x : ℝ) :
    Tendsto (fun h => exactWave sine m h x) atTop (𝓝 (limitWave m x)) := by
  have H := ((continuous_basic (leftDirichlet m)).1.tendsto ((0, (m : ℝ) + 1 / 2), x)).comp
    ((tendsto_parameter sine m).prodMk_nhds (tendsto_const_nhds (x := x)))
  simpa only [Function.comp_def, Function.uncurry_def, exactWave, limitWave] using H

/-- The limiting mode is a nonzero multiple of the corresponding Hermite mode. -/
private theorem hermiteMode_eq_mul_limitWave (m : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ hermiteMode m = fun x => c * limitWave m x := by
  let odd := leftDirichlet m
  have hE : ODE.IsSturmLiouvilleSolution (potential (0 : ℝ)) ((m : ℝ) + 1 / 2) (hermiteMode m) := by
    rw [funext potential_zero]
    exact hermiteMode_equation m
  have hbc : if odd then hermiteMode m 0 = 0 else deriv (hermiteMode m) 0 = 0 := by
    by_cases hm : Even m <;> simpa [odd, leftDirichlet, hm] using hermiteMode_left m
  let c : ℝ := if odd then deriv (hermiteMode m) 0 else hermiteMode m 0
  have hUeq : hermiteMode m = fun x => c * limitWave m x :=
    isSturmLiouvilleSolution_eq_mul_basicSolution (continuous_potential' 0) hE hbc
  exact ⟨c, fun hc => hermiteMode_ne_zero m (by rw [hUeq, hc]; funext x; simp), hUeq⟩

/-- The squared derivative is nonincreasing on the forbidden interval. -/
private theorem exactWave_deriv_sq_antitoneOn (sine : Bool) (m : ℕ) {h R : ℝ}
    (hh : 0 < h) (hR : 0 ≤ R) (hL : R ≤ length h)
    (hV : energy sine m h < potential (inverseRadius h) R)
    (hTail : ∀ y ∈ Icc R (length h),
      exactWave sine m h y * deriv (exactWave sine m h) y ≤ 0) :
    AntitoneOn (fun y => deriv (exactWave sine m h) y ^ 2) (Icc R (length h)) := by
  let U := exactWave sine m h
  let odd := leftDirichlet m
  have hUd (y : ℝ) : HasDerivAt (fun z => deriv U z ^ 2)
      (2 * (potential (inverseRadius h) y - energy sine m h) * (U y * deriv U y)) y :=
    (((basic_data odd (parameter sine m h)).2.2.2 y).pow 2).congr_deriv (by
      simp only [U, exactWave, parameter, odd]
      ring1)
  show AntitoneOn (fun y => deriv U y ^ 2) (Icc R (length h))
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc R (length h))
    (f' := fun y => 2 * (potential (inverseRadius h) y - energy sine m h) *
      (U y * deriv U y)) (fun y _ => (hUd y).continuousAt.continuousWithinAt)
    (fun y _ => (hUd y).hasDerivWithinAt) ?_
  intro y hy
  have hy' := interior_subset hy
  have hV' := (potential_monoOn hh) ⟨hR, hL⟩
    ⟨hR.trans hy'.1, hy'.2⟩ hy'.1
  have hE' : 0 ≤ potential (inverseRadius h) y - energy sine m h :=
    sub_nonneg.mpr (hV.le.trans hV')
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hTail y hy')

/-- The true mode and its derivative are uniformly bounded on the growing interval. -/
private theorem exactWave_bounded (sine : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in atTop, ∀ x ∈ Icc 0 (length h),
      |exactWave sine m h x| ≤ C ∧ |deriv (exactWave sine m h) x| ≤ C := by
  let odd := leftDirichlet m
  let p₀ : ℝ × ℝ := (0, (m : ℝ) + 1 / 2)
  let B : ℝ := 1 + (((m / 2 : ℕ) : ℝ) + 1) ^ 2 * π ^ 2
  let R : ℝ := 2 * (|B| + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hP : B < potential 0 R := by rw [potential_zero]; dsimp [R]; nlinarith [le_abs_self B]
  have hEB : ∀ᶠ h in atTop, energy sine m h ≤ B := (energy_bounded sine m).mono fun _ h => h.2
  have hVR : Tendsto (fun h => potential (inverseRadius h) R) atTop (𝓝 (potential 0 R)) :=
    ((continuous_potential.comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
      tendsto_inverseRadius
  let G (p : (ℝ × ℝ) × ℝ) := |basic odd p.1 p.2| + |deriv (basic odd p.1) p.2|
  have hG : Continuous G := (continuous_basic odd).1.abs.add (continuous_basic odd).2.abs
  let S := Metric.closedBall p₀ 1 ×ˢ Icc 0 R
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hS.image hG).bddAbove
  let C := max M 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hPc : ∀ᶠ h in atTop, parameter sine m h ∈ Metric.closedBall p₀ 1 :=
    (tendsto_parameter sine m).eventually (Metric.closedBall_mem_nhds p₀ zero_lt_one)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), tail_product hR hP hEB, hEB,
    hVR.eventually (eventually_gt_nhds hP), hPc] with h hh hTail hE hV hc
  let U := exactWave sine m h
  have hsmall (x : ℝ) (hx : x ∈ Icc 0 R) : |U x| ≤ C ∧ |deriv U x| ≤ C := by
    have H := (hM (mem_image_of_mem G (show (parameter sine m h, x) ∈ S from ⟨hc, hx⟩))).trans
      (le_max_left M 1)
    change |U x| + |deriv U x| ≤ C at H
    constructor <;> linarith [abs_nonneg (U x), abs_nonneg (deriv U x)]
  intro x hx
  by_cases hxr : x ≤ R
  · exact hsmall x ⟨hx.1, hxr⟩
  have hRmem : R ∈ Icc R (length h) := ⟨le_rfl, hTail.1.le⟩
  have hxmem : x ∈ Icc R (length h) := ⟨(not_le.mp hxr).le, hx.2⟩
  have hmono := basic_sq_antitoneOn odd (parameter sine m h) (convex_Icc R (length h)) hTail.2
  have hmono' := exactWave_deriv_sq_antitoneOn sine m hh hR.le hTail.1.le
    (hE.trans_lt hV) hTail.2
  have hRoot (a b : ℝ) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ |b| := by
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h
  obtain ⟨hR₀, hR₁⟩ := hsmall R ⟨hR.le, le_rfl⟩
  exact ⟨(hRoot _ _ (hmono hRmem hxmem hxmem.1)).trans hR₀,
    (hRoot _ _ (hmono' hRmem hxmem hxmem.1)).trans hR₁⟩

/-- The Hermite quasimode in the linearly scaled Mathieu coordinate. -/
private def approximateWave (m : ℕ) (h x : ℝ) : ℝ :=
  waveApproximation m h⁻¹ (coordinate h x)

/-- The first derivative of the composed Hermite quasimode. -/
private theorem hasDerivAt_approximateWave (m : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    HasDerivAt (approximateWave m h)
      (deriv (waveApproximation m h⁻¹ : ℝ → ℝ) (coordinate h x) *
        Real.cos (x / (2 * Real.sqrt h))) x :=
  ((hasDerivAt_waveApproximation m h⁻¹ (coordinate h x)).differentiableAt.hasDerivAt.comp x
    (hasDerivAt_coordinate hh x))

/-- The second derivative of the composed Hermite quasimode. -/
private theorem approximateWave_hasDerivAt_deriv (m : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    HasDerivAt (deriv (approximateWave m h))
      (deriv (deriv (waveApproximation m h⁻¹ : ℝ → ℝ)) (coordinate h x) *
        Real.cos (x / (2 * Real.sqrt h)) ^ 2 -
        deriv (waveApproximation m h⁻¹ : ℝ → ℝ) (coordinate h x) * coordinate h x / (4 * h)) x := by
  rw [funext fun y => (hasDerivAt_approximateWave m hh y).deriv]
  have H := (((waveApproximation_hasDerivAt_deriv m h⁻¹
    (coordinate h x)).differentiableAt.hasDerivAt.comp x (hasDerivAt_coordinate hh x)).mul
      (hasDerivAt_coordinate_cos h x))
  exact H.congr_deriv (by simp only [Function.comp_apply]; ring1)

/-- The composed quasimode solves the scaled Mathieu equation up to its residual. -/
private theorem approximateWave_residual (m : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    -deriv (deriv (approximateWave m h)) x +
      (potential (inverseRadius h) x - energyApproximation m h⁻¹) * approximateWave m h x =
    h⁻¹ ^ 7 * residualWave m h⁻¹ (coordinate h x) := by
  rw [(approximateWave_hasDerivAt_deriv m hh x).deriv, coordinate_potential hh,
    coordinate_cos_sq hh]
  dsimp only [approximateWave]
  linear_combination waveApproximation_residual m h⁻¹ (coordinate h x)

/-- Each Hermite coefficient obeys the same separated midpoint boundary condition. -/
private theorem waveCoefficient_left (m k : ℕ) :
    if Even m then deriv (waveCoefficient m k : ℝ → ℝ) 0 = 0 else waveCoefficient m k 0 = 0 := by
  let v := modeVector m k
  have hp (i : ℤ) (hi : i ∈ v.support) : Even ((m : ℤ) + i).toNat ↔ Even m := by
    have H := modeVector_nonneg m k i hi
    have he : i % 2 = 0 := by
      by_contra hn
      exact Finsupp.mem_support_iff.mp hi (modeCoefficient_eq_zero_of_odd m k hn)
    simp only [Nat.even_iff]
    omega
  have hProfile (i : ℤ) (hi : i ∈ v.support) :
      if Even m then deriv (profile ((m : ℤ) + i)) 0 = 0 else profile ((m : ℤ) + i) 0 = 0 := by
    let n := (m : ℤ) + i
    have he : profile n = fun x =>
        Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π) * hermiteMode n.toNat x := by
      funext x
      simp only [profile, ite_eq_left (modeVector_nonneg m k i hi), n]
    have hderiv : deriv (profile n) 0 =
        Real.sqrt ((n.toNat.factorial : ℝ) * Real.sqrt π) * deriv (hermiteMode n.toNat) 0 := by
      rw [he]
      exact (((hermiteMode_equation n.toNat).1 0).hasDerivAt.const_mul _).deriv
    have h := hermiteMode_left n.toNat
    by_cases hm : Even m
    · have hEven : Even n.toNat := (hp i hi).mpr hm
      rw [ite_eq_left hm]
      change deriv (profile n) 0 = 0
      rw [ite_eq_left hEven] at h
      rw [hderiv, h, mul_zero]
    · have hnot : ¬ Even n.toNat := mt (hp i hi).mp hm
      rw [ite_eq_right hm]
      change profile n 0 = 0
      rw [ite_eq_right hnot] at h
      simp only [he, h, mul_zero]
  by_cases hm : Even m
  · rw [ite_eq_left hm, waveCoefficient, (hasDerivAt_wave m v 0).deriv]
    apply Finset.sum_eq_zero
    intro i hi
    have H := hProfile i hi
    rw [ite_eq_left hm] at H
    rw [H, mul_zero]
  · rw [ite_eq_right hm, waveCoefficient, wave_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have H := hProfile i hi
    rw [ite_eq_right hm] at H
    rw [H, mul_zero]

/-- The quasimode obeys the midpoint boundary condition. -/
private theorem approximateWave_left (m : ℕ) {h : ℝ} (hh : 0 < h) :
    if Even m then deriv (approximateWave m h) 0 = 0 else approximateWave m h 0 = 0 := by
  by_cases hm : Even m
  · rw [ite_eq_left hm, (hasDerivAt_approximateWave m hh 0).deriv, coordinate_zero,
      (hasDerivAt_waveApproximation m h⁻¹ 0).deriv]
    rw [Finset.sum_eq_zero fun k _ => by simp [show deriv (waveCoefficient m k : ℝ → ℝ) 0 = 0
      by simpa [hm] using waveCoefficient_left m k], zero_mul]
  · rw [ite_eq_right hm]
    simp only [approximateWave, coordinate_zero, waveApproximation,
      sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun k _ => by
      have hk : waveCoefficient m k 0 = 0 := by simpa [hm] using waveCoefficient_left m k
      simp [hk]

/-- The quasimode derivative vanishes at the far endpoint. -/
private theorem approximateWave_deriv_length (m : ℕ) {h : ℝ} (hh : 0 < h) :
    deriv (approximateWave m h) (length h) = 0 := by
  rw [(hasDerivAt_approximateWave m hh (length h)).deriv, (coordinate_length hh).2, mul_zero]

/-- The quasimode converges pointwise to its central Hermite profile. -/
private theorem tendsto_approximateWave (m : ℕ) (x : ℝ) :
    Tendsto (fun h => approximateWave m h x) atTop (𝓝 (profile m x)) := by
  have hInv : Tendsto (fun h : ℝ => h⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have H := tendsto_finsetSum (Finset.range 7) (fun k _ =>
    (hInv.pow k).mul (((waveCoefficient m k).continuous.tendsto x).comp (tendsto_coordinate x)))
  have hS : ∑ k ∈ Finset.range 7, (0 : ℝ) ^ k * waveCoefficient m k x = profile m x := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [hS] at H
  simpa only [approximateWave, waveApproximation, sum_apply, smul_apply, smul_eq_mul,
    Function.comp_def] using H

/-- Uniform Schwartz decay for the finite polynomial family. -/
private theorem schwartzPartialSum_weighted (p N : ℕ) (w : ℕ → 𝓢(ℝ, ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ,
      (1 + |x| ^ p) * |(∑ k ∈ Finset.range N, t ^ k • w k) x| ≤ C := by
  let C := ∑ k ∈ Finset.range N,
    ((SchwartzMap.seminorm ℝ 0 0) (w k) + (SchwartzMap.seminorm ℝ p 0) (w k))
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro t ht x
  have H := SchwartzMap.one_add_pow_mul_abs_sum_smul_le p (Finset.range N) w
    (fun k => t ^ k) (fun k _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg t) ht) x
  exact H.trans (le_max_left _ _)

/-- The quadratic decay bound persists after the coordinate change. -/
private theorem schwartzPartialSum_coordinate_bound (N : ℕ) (w : ℕ → 𝓢(ℝ, ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℝ}, 1 ≤ h → ∀ x ∈ Icc 0 (length h),
      |(∑ k ∈ Finset.range N, h⁻¹ ^ k • w k) (coordinate h x)| ≤ C * (1 + x ^ 2)⁻¹ := by
  obtain ⟨C, hC, hS⟩ := schwartzPartialSum_weighted 2 N w
  let K := 1 + (π / 2) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro h hh x hx
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hInv : |h⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hh')]; exact inv_le_one_of_one_le₀ hh
  have hlow := coordinate_lower hh' hx
  have hxπ : x ≤ π / 2 * coordinate h x := by
    have H := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ π / 2)
    rwa [show π / 2 * (2 / π * x) = x by field_simp [Real.pi_ne_zero]] at H
  have hsq : 1 + x ^ 2 ≤ K * (1 + |coordinate h x| ^ 2) := by
    dsimp [K]
    have H := pow_le_pow_left₀ hx.1 hxπ 2
    rw [mul_pow] at H
    rw [sq_abs]
    nlinarith [sq_nonneg (π / 2), sq_nonneg (coordinate h x)]
  let A := |(∑ k ∈ Finset.range N, h⁻¹ ^ k • w k) (coordinate h x)|
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    A * (1 + x ^ 2) ≤ A * (K * (1 + |coordinate h x| ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = K * ((1 + |coordinate h x| ^ 2) * A) := by ring1
    _ ≤ K * C := mul_le_mul_of_nonneg_left (hS _ hInv _) hK.le

/-- Uniform quadratic decay of the quasimode on the Mathieu interval. -/
private theorem approximateWave_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℝ}, 1 ≤ h → ∀ x ∈ Icc 0 (length h),
      |approximateWave m h x| ≤ C * (1 + x ^ 2)⁻¹ :=
  schwartzPartialSum_coordinate_bound 7 (waveCoefficient m)

/-- Uniform quadratic decay of the residual on the Mathieu interval. -/
private theorem residualWave_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℝ}, 1 ≤ h → ∀ x ∈ Icc 0 (length h),
      |residualWave m h⁻¹ (coordinate h x)| ≤ C * (1 + x ^ 2)⁻¹ :=
  schwartzPartialSum_coordinate_bound 6 (fun k => errorCoefficient m (k + 7))

/-- Schwartz decay makes the far endpoint term of order seven. -/
private theorem approximateWave_bound_at_length (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℝ}, 1 ≤ h → |approximateWave m h (length h)| ≤ C * h⁻¹ ^ 7 := by
  obtain ⟨C, hC, hS⟩ := schwartzPartialSum_weighted 14 7 (waveCoefficient m)
  refine ⟨C, hC, ?_⟩
  intro h hh
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hInv : |h⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hh')]; exact inv_le_one_of_one_le₀ hh
  have hW := hS h⁻¹ hInv (coordinate h (length h))
  have hD : h ^ 7 ≤ 1 + |coordinate h (length h)| ^ 14 := by
    rw [(coordinate_length hh').1, abs_of_nonneg (by positivity), mul_pow,
      show (14 : ℕ) = 2 * 7 by norm_num, pow_mul (Real.sqrt h), Real.sq_sqrt hh'.le]
    have H := le_mul_of_one_le_left (show 0 ≤ h ^ 7 by positivity)
      (show 1 ≤ (2 : ℝ) ^ (2 * 7) by norm_num)
    linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hD (abs_nonneg _)).trans (by
    simp only [approximateWave, waveApproximation, mul_comm (abs _)]
    exact hW)

/-- The integral pairing of the true mode with its quasimode. -/
private def pairing (sine : Bool) (m : ℕ) (h : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(length h), exactWave sine m h x * approximateWave m h x

/-- The leading Hermite profile is proportional to the limiting true mode. -/
private theorem profile_eq_mul_limitWave (m : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ profile m = fun x => c * limitWave m x := by
  obtain ⟨c, hc, he⟩ := hermiteMode_eq_mul_limitWave m
  let a := Real.sqrt ((m.factorial : ℝ) * Real.sqrt π)
  refine ⟨a * c, mul_ne_zero (by dsimp [a]; positivity) hc, ?_⟩
  ext x
  simp [profile, a, he, mul_assoc]

/-- The squared leading Hermite profile has positive mass on the half-line. -/
private theorem integral_profile_sq_pos (m : ℕ) :
    0 < ∫ x in Ioi (0 : ℝ), profile m x ^ 2 := by
  let f := profileSchwartz m
  have hf : ⇑f = profile m := funext (profileSchwartz_apply m)
  have he : Integrable (fun x => f x ^ 2) := by
    refine (f.integrable.norm.const_mul ((SchwartzMap.seminorm ℝ 0 0) f)).mono'
      (f.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have H := f.norm_le_seminorm ℝ x
    rw [norm_pow]
    simpa [pow_two, mul_comm, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right H (norm_nonneg (f x))
  rw [← hf]
  have hNonneg := ae_of_all (volume.restrict (Ioi (0 : ℝ))) (fun x => sq_nonneg (f x))
  apply (setIntegral_pos_iff_support_of_nonneg_ae hNonneg he.integrableOn).2
  have hOpen : IsOpen (Function.support (fun x => f x ^ 2) ∩ Ioi (0 : ℝ)) :=
    (isOpen_ne.preimage (f.continuous.pow 2)).inter isOpen_Ioi
  apply hOpen.measure_pos volume
  by_contra! h
  have hFin := (hermiteMode_roots m).1
  apply (Set.Ioi_infinite (0 : ℝ)).not_finite
  apply hFin.subset
  intro x hx
  refine ⟨hx, ?_⟩
  have hz : f x = 0 := by
    by_contra hf'
    have hx' : x ∈ Function.support (fun x => f x ^ 2) ∩ Ioi (0 : ℝ) :=
      ⟨pow_ne_zero 2 hf', hx⟩
    rwa [h] at hx'
  rw [hf, profile, ite_eq_left (Int.natCast_nonneg m)] at hz
  simp only [Int.toNat_natCast] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

/-- The limit pairing is a nonzero multiple of a squared Hermite norm. -/
private theorem pairing_limit_ne_zero (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), limitWave m x * profile m x) ≠ 0 := by
  obtain ⟨c, hc, he⟩ := profile_eq_mul_limitWave m
  have h (x : ℝ) : limitWave m x * profile m x = c⁻¹ * profile m x ^ 2 := by
    rw [he]
    simp
    field_simp
  simpa only [h, integral_const_mul] using
    mul_ne_zero (inv_ne_zero hc) (integral_profile_sq_pos m).ne'

/-- The exact and approximate modes converge in their integral pairing. -/
private theorem tendsto_pairing (sine : Bool) (m : ℕ) :
    Tendsto (pairing sine m) atTop (𝓝 (∫ x in Ioi (0 : ℝ), limitWave m x * profile m x)) := by
  obtain ⟨C, hC, hExact⟩ := exactWave_bounded sine m
  obtain ⟨D, hD, hApprox⟩ := approximateWave_bound m
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (h : ℝ) := (Iic (length h)).indicator
    (fun x => exactWave sine m h x * approximateWave m h x)
  let H (x : ℝ) := C * D * (1 + x ^ 2)⁻¹
  have hInt : Integrable H μ :=
    (integrable_inv_one_add_sq.const_mul (C * D)).restrict
  have hMeas : ∀ᶠ h in atTop, AEStronglyMeasurable (F h) μ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    have hE := (basic_data (leftDirichlet m) (parameter sine m h)).2.2.1.continuous
    have hA := (show Differentiable ℝ (approximateWave m h) from fun x =>
      (hasDerivAt_approximateWave m hh x).differentiableAt).continuous
    exact ((hE.mul hA).stronglyMeasurable.indicator measurableSet_Iic).aestronglyMeasurable
  have hBound : ∀ᶠ h in atTop, ∀ᵐ x ∂μ, ‖F h x‖ ≤ H x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hExact] with h hh hE
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with x hx
    by_cases hx' : x ∈ Iic (length h)
    · dsimp only [F]
      rw [indicator_of_mem hx', Real.norm_eq_abs, abs_mul]
      have hI : x ∈ Icc 0 (length h) := ⟨(mem_Ioi.mp hx).le, hx'⟩
      calc
        |exactWave sine m h x| * |approximateWave m h x| ≤ C * (D * (1 + x ^ 2)⁻¹) :=
          mul_le_mul ((hE x hI).1) (hApprox hh x hI) (abs_nonneg _) hC.le
        _ = H x := by simp only [H]; ring1
    · dsimp only [F]
      rw [indicator_of_notMem hx', norm_zero]
      dsimp [H]
      positivity
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun h => F h x) atTop (𝓝 (limitWave m x * profile m x)) := by
    apply ae_of_all
    intro x
    refine ((tendsto_exactWave sine m x).mul (tendsto_approximateWave m x)).congr' ?_
    filter_upwards [tendsto_length.eventually_ge_atTop x] with h hx
    dsimp only [F]
    rw [indicator_of_mem (show x ∈ Iic (length h) from hx)]
  have h := tendsto_integral_filter_of_dominated_convergence H hMeas hBound hInt hLim
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  have hL : 0 ≤ length h := by unfold length; positivity
  dsimp only [F, μ]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic (length h) ∩ Ioi (0 : ℝ) = Ioc 0 (length h) by ext; simp [and_comm],
    pairing, intervalIntegral.integral_of_le hL]

/-- The true mode satisfies the separated midpoint boundary condition. -/
private theorem exactWave_left (sine : Bool) (m : ℕ) (h : ℝ) :
    if Even m then deriv (exactWave sine m h) 0 = 0 else exactWave sine m h 0 = 0 := by
  by_cases hm : Even m
  · simpa [exactWave, leftDirichlet, hm, basicInitSlope] using
      (basic_data false (parameter sine m h)).2.1
  · simpa [exactWave, leftDirichlet, hm, basicInitValue] using
      (basic_data true (parameter sine m h)).1

/-- The residual paired with the true mode, before its scalar prefactor. -/
private def residualIntegral (sine : Bool) (m : ℕ) (h : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(length h), exactWave sine m h x * residualWave m h⁻¹ (coordinate h x)

/-- The integral of the residual is bounded uniformly in the parameter. -/
private theorem residualIntegral_bound (sine : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in atTop, |residualIntegral sine m h| ≤ C := by
  obtain ⟨C, hC, hExact⟩ := exactWave_bounded sine m
  obtain ⟨D, hD, hResidual⟩ := residualWave_bound m
  let K (x : ℝ) := C * D * (1 + x ^ 2)⁻¹
  have hK : Integrable K := integrable_inv_one_add_sq.const_mul _
  have hKpos (x : ℝ) : 0 ≤ K x := by dsimp [K]; positivity
  refine ⟨∫ x, K x, integral_nonneg hKpos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hExact] with h hh hE
  have hL : 0 ≤ length h := by unfold length; positivity
  let f (x : ℝ) := exactWave sine m h x * residualWave m h⁻¹ (coordinate h x)
  have hEcont := (basic_data (leftDirichlet m) (parameter sine m h)).2.2.1.continuous
  have hf : Continuous f := hEcont.mul ((residualWave m h⁻¹).continuous.comp (by
    unfold coordinate
    fun_prop))
  have hKint : IntervalIntegrable K volume 0 (length h) := hK.intervalIntegrable
  calc
    |residualIntegral sine m h| ≤ ∫ x in (0 : ℝ)..(length h), ‖f x‖ := by
      simpa only [Real.norm_eq_abs, residualIntegral, f] using
        intervalIntegral.norm_integral_le_integral_norm
        (f := f) (μ := volume) hL
    _ ≤ ∫ x in (0 : ℝ)..(length h), K x :=
      intervalIntegral.integral_mono_on hL (hf.norm.intervalIntegrable _ _) hKint (fun x hx => by
        simp only [Real.norm_eq_abs, f, abs_mul]
        simpa [K, mul_assoc] using mul_le_mul (hE x hx).1 (hResidual hh x hx) (abs_nonneg _) hC.le)
    _ ≤ ∫ x, K x := by
      rw [intervalIntegral.integral_of_le hL]
      exact setIntegral_le_integral hK (ae_of_all _ hKpos)

/-- Integrating the Wronskian compares the true and truncated energies. -/
private theorem pairing_residual_identity (sine : Bool) (m : ℕ) {h : ℝ} (hh : 0 < h) :
    (energy sine m h - energyApproximation m h⁻¹) * pairing sine m h =
      h⁻¹ ^ 7 * residualIntegral sine m h -
        deriv (exactWave sine m h) (length h) * approximateWave m h (length h) := by
  let F := exactWave sine m h
  let Q := approximateWave m h
  let R (x : ℝ) := residualWave m h⁻¹ (coordinate h x)
  let E := energy sine m h
  let A := energyApproximation m h⁻¹
  let V := potential (inverseRadius h)
  let W (x : ℝ) := deriv F x * Q x - F x * deriv Q x
  have hF : ODE.IsSturmLiouvilleSolution V E F :=
    (basic_data (leftDirichlet m) (parameter sine m h)).2.2
  have hQ (x : ℝ) : HasDerivAt Q (deriv Q x) x :=
    (hasDerivAt_approximateWave m hh x).differentiableAt.hasDerivAt
  have hQ₂ (x : ℝ) : HasDerivAt (deriv Q) ((V x - A) * Q x - h⁻¹ ^ 7 * R x) x :=
    (approximateWave_hasDerivAt_deriv m hh x).differentiableAt.hasDerivAt.congr_deriv (by
      have H := approximateWave_residual m hh x
      linear_combination -H)
  have hW (x : ℝ) : HasDerivAt W ((A - E) * (F x * Q x) + h⁻¹ ^ 7 * (F x * R x)) x :=
    (((hF.2 x).mul (hQ x)).sub ((hF.hasDerivAt x).mul (hQ₂ x))).congr_deriv (by ring1)
  have hW0 : W 0 = 0 := by
    have h1 := exactWave_left sine m h
    have h2 := approximateWave_left m hh
    by_cases hm : Even m
    · rw [ite_eq_left hm] at h1 h2
      simp only [W, F, Q, h1, h2, zero_mul, mul_zero, sub_self]
    · rw [ite_eq_right hm] at h1 h2
      simp only [W, F, Q, h1, h2, zero_mul, mul_zero, sub_self]
  have hWL : W (length h) = deriv F (length h) * Q (length h) := by
    simp [W, Q, approximateWave_deriv_length m hh]
  have hF0 : Continuous F := hF.1.continuous
  have hQ0 : Continuous Q :=
    (show Differentiable ℝ Q from fun x => (hQ x).differentiableAt).continuous
  have hR : Continuous R := (residualWave m h⁻¹).continuous.comp (by
    unfold coordinate
    fun_prop)
  have hFQ : IntervalIntegrable (fun x => F x * Q x) volume 0 (length h) :=
    (hF0.mul hQ0).intervalIntegrable 0 (length h)
  have hFR : IntervalIntegrable (fun x => F x * R x) volume 0 (length h) :=
    (hF0.mul hR).intervalIntegrable 0 (length h)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := length h)
    (fun x _ => hW x) ((hFQ.const_mul (A - E)).add (hFR.const_mul (h⁻¹ ^ 7)))
  rw [intervalIntegral.integral_add (hFQ.const_mul (A - E)) (hFR.const_mul (h⁻¹ ^ 7)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hWL, hW0, sub_zero] at hInt
  change (A - E) * pairing sine m h + h⁻¹ ^ 7 * residualIntegral sine m h =
    deriv F (length h) * Q (length h) at hInt
  linear_combination -hInt

/-- The scaled energy differs from its quasimode energy by order seven. -/
private theorem energy_sub_isBigO (sine : Bool) (m : ℕ) :
    (fun h : ℝ => energy sine m h - energyApproximation m h⁻¹) =O[atTop]
      (fun h : ℝ => h⁻¹ ^ 7) := by
  let P := ∫ x in Ioi (0 : ℝ), limitWave m x * profile m x
  have hP : 0 < |P| := abs_pos.mpr (pairing_limit_ne_zero m)
  have hPair : ∀ᶠ h in atTop, |P| / 2 ≤ |pairing sine m h| :=
    ((tendsto_pairing sine m).abs).eventually (eventually_ge_nhds (by linarith : |P| / 2 < |P|))
  obtain ⟨C, hC, hE⟩ := exactWave_bounded sine m
  obtain ⟨D, -, hQ⟩ := approximateWave_bound_at_length m
  obtain ⟨M, -, hR⟩ := residualIntegral_bound sine m
  refine IsBigO.of_bound ((M + C * D) / (|P| / 2)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hPair, hE, hR] with h hh hp he hr
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hL : length h ∈ Icc 0 (length h) := ⟨by unfold length; positivity, le_rfl⟩
  let b := h⁻¹ ^ 7
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have H := pairing_residual_identity sine m hh'
  have hEq : |energy sine m h - energyApproximation m h⁻¹| * |pairing sine m h| =
      |b * residualIntegral sine m h -
        deriv (exactWave sine m h) (length h) * approximateWave m h (length h)| := by
    rw [← abs_mul, H]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ h⁻¹ ^ 7 from hb)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < |P| / 2)]
  calc
    |energy sine m h - energyApproximation m h⁻¹| * (|P| / 2) ≤
        |energy sine m h - energyApproximation m h⁻¹| * |pairing sine m h| :=
      mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ ≤ b * M + C * (D * b) := by
      rw [hEq]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hr hb)
        (mul_le_mul (he _ hL).2 (hQ hh) (abs_nonneg _) hC.le)
    _ = (M + C * D) * b := by ring1

/-- The angular Mathieu characteristic values have the same finite harmonic-oscillator
expansion for both boundary conditions at the far endpoint. The uniform error estimate
comes from integrating the Wronskian of the exact and approximate modes. -/
public theorem characteristicValue_large_q_expansion (sine : Bool) (m : ℕ) :
    (fun h : ℝ =>
      (if sine then mathieuB (m + 1) (h ^ 2) else mathieuA m (h ^ 2)) -
      (-2 * h ^ 2 + 2 * (2 * m + 1 : ℝ) * h -
      ((2 * m + 1 : ℝ) ^ 2 + 1) / 8 - ((2 * m + 1 : ℝ) ^ 3 + 3 * (2 * m + 1)) / (2 ^ 7 * h) -
      (5 * (2 * m + 1 : ℝ) ^ 4 + 34 * (2 * m + 1) ^ 2 + 9) / (2 ^ 12 * h ^ 2) -
      (33 * (2 * m + 1 : ℝ) ^ 5 + 410 * (2 * m + 1) ^ 3 + 405 * (2 * m + 1)) / (2 ^ 17 * h ^ 3) -
      (63 * (2 * m + 1 : ℝ) ^ 6 + 1260 * (2 * m + 1) ^ 4 + 2943 * (2 * m + 1) ^ 2 + 486) /
        (2 ^ 20 * h ^ 4) -
      (527 * (2 * m + 1 : ℝ) ^ 7 + 15617 * (2 * m + 1) ^ 5 + 69001 * (2 * m + 1) ^ 3 +
        41607 * (2 * m + 1)) / (2 ^ 25 * h ^ 5))) =O[atTop] (fun h => h⁻¹ ^ 6) := by
  have H := ((isBigO_refl (fun h : ℝ => h) atTop).mul (energy_sub_isBigO sine m)).const_mul_left 4
  refine H.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    rw [energy, energyApproximation_explicit, characteristicValue]
    field_simp [hh.ne']
    ring1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    field_simp [hh.ne']

end DLMF.Mathieu.OscillatorExpansion
