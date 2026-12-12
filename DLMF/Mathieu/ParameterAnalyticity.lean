/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.FundamentalSolutions
public import Mathlib.Analysis.Analytic.Basic
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphic dependence of Mathieu's fundamental solutions

The increments of the Picard series integrate along the segment from zero to the argument.
They are jointly holomorphic in both parameters and the argument. On bounded parameter
and argument sets a factorial majorant gives normal convergence.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology BigOperators

namespace DLMF.Mathieu

/-- Linear operator for the first order Mathieu system. -/
private def jetMap (p : ℂ × ℂ) (z : ℂ) : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((2 * p.2 * Complex.cos (2 * z) - p.1) • ContinuousLinearMap.fst ℂ ℂ ℂ)

/-- Action of the Mathieu system on a function and its derivative. -/
private theorem jetMap_apply (p : ℂ × ℂ) (z : ℂ) (u : ℂ × ℂ) :
    jetMap p z u = (u.2, (2 * p.2 * Complex.cos (2 * z) - p.1) * u.1) := rfl

/-- Successive Picard increments for the Mathieu system. -/
private def picardIncrement (u : ℂ × ℂ) : ℕ → ((ℂ × ℂ) × ℂ) → ℂ × ℂ
  | 0, _ => u
  | n + 1, (p, z) => z • ∫ s : ℝ in (0 : ℝ)..1,
      jetMap p ((s : ℂ) * z) (picardIncrement u n (p, (s : ℂ) * z))

/-- Analyticity of each Picard increment. -/
private theorem analyticAt_picardIncrement (u : ℂ × ℂ) (n : ℕ) (x : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (picardIncrement u n) x := by
  induction n generalizing x with
  | zero => exact analyticAt_const
  | succ n ih =>
    let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
    let ψ (s : ℝ) : ℂ := (max 0 (min 1 s) : ℝ)
    let μ := (volume : Measure ℝ).restrict (Icc 0 1)
    have hK : IsCompact K := isCompact_Icc.image continuous_ofReal
    have hψ : Continuous ψ :=
      continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id'))
    have hψK (s : ℝ) : ψ s ∈ K :=
      ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
    have hψI (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ψ s = (s : ℂ) := by
      simp [ψ, min_eq_right hs.2, max_eq_right hs.1]
    let F (z : ((ℂ × ℂ) × ℂ) × ℂ) :=
      jetMap z.1.1 (z.2 * z.1.2) (picardIncrement u n (z.1.1, z.2 * z.1.2))
    have hF (y : ℂ) (_ : y ∈ K) : AnalyticAt ℂ F (x, y) := by
      have hp : AnalyticAt ℂ (fun z : ((ℂ × ℂ) × ℂ) × ℂ => z.1.1) (x, y) :=
        analyticAt_fst.comp analyticAt_fst
      have hz : AnalyticAt ℂ (fun z : ((ℂ × ℂ) × ℂ) × ℂ => z.2 * z.1.2) (x, y) :=
        analyticAt_snd.mul (analyticAt_snd.comp analyticAt_fst)
      let G (z : ((ℂ × ℂ) × ℂ) × ℂ) := (z.1.1, z.2 * z.1.2)
      have hG : AnalyticAt ℂ G (x, y) := hp.prod hz
      have hU := (ih (G (x, y))).comp hG
      have htwo : AnalyticAt ℂ (fun _ : ((ℂ × ℂ) × ℂ) × ℂ => (2 : ℂ)) (x, y) :=
        analyticAt_const
      have hcos := Complex.analyticAt_cos.comp (htwo.mul hz)
      have hQ := (htwo.mul (analyticAt_snd.comp hp)).mul hcos
      have hA := (hQ.sub (analyticAt_fst.comp hp)).mul (analyticAt_fst.comp hU)
      exact (analyticAt_snd.comp hU).prod hA
    have hI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ))).ne
    have hag := TauCeti.analyticAt_integral_smul (μ := μ) (g := fun _ : ℝ => (1 : ℂ))
      hK hψ hψK hF (integrable_const (1 : ℂ))
    simp only [one_smul] at hag
    have hEq : picardIncrement u (n + 1) = fun v => v.2 • ∫ s : ℝ, F (v, ψ s) ∂μ := by
      funext v
      change v.2 • (∫ s : ℝ in (0 : ℝ)..1, jetMap v.1 ((s : ℂ) * v.2)
          (picardIncrement u n (v.1, (s : ℂ) * v.2))) = _
      rw [intervalIntegral.integral_of_le zero_le_one]
      congr 1
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      dsimp only [F]
      rw [hψI s hs]
    rw [hEq]
    exact analyticAt_snd.smul hag

/-- Uniform bound for the system on a disk. -/
private def jetBound (p : ℂ × ℂ) (R : ℝ) : ℝ := 1 + (2 * Real.exp (2 * R) + 1) * ‖p‖

/-- The system bound is nonnegative. -/
private theorem jetBound_nonneg (p : ℂ × ℂ) (R : ℝ) : 0 ≤ jetBound p R := by
  unfold jetBound
  positivity

/-- Estimate the operator norm of the Mathieu system. -/
private theorem norm_jetMap_le (p : ℂ × ℂ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (u : ℂ × ℂ) :
    ‖jetMap p z u‖ ≤ jetBound p R * ‖u‖ := by
  have hcos : ‖Complex.cos (2 * z)‖ ≤ Real.exp (2 * R) := by
    refine (Complex.norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    exact (Complex.abs_im_le_norm _).trans (by
      simpa only [norm_mul, Complex.norm_ofNat] using
        (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 2)))
  have hcoef : ‖2 * p.2 * Complex.cos (2 * z) - p.1‖ ≤
      (2 * Real.exp (2 * R) + 1) * ‖p‖ := by
    calc
      _ ≤ ‖2 * p.2 * Complex.cos (2 * z)‖ + ‖p.1‖ := norm_sub_le _ _
      _ ≤ 2 * ‖p‖ * Real.exp (2 * R) + ‖p‖ := by
        simp only [norm_mul, Complex.norm_ofNat]
        gcongr
        · exact norm_snd_le p
        · exact norm_fst_le p
      _ = _ := by ring
  change max ‖u.2‖ ‖(2 * p.2 * Complex.cos (2 * z) - p.1) * u.1‖ ≤ _
  dsimp only [jetBound]
  apply max_le
  · exact (norm_snd_le u).trans (le_mul_of_one_le_left (norm_nonneg _) (by
      exact le_add_of_nonneg_right (by positivity)))
  · rw [norm_mul]
    refine (mul_le_mul hcoef (norm_fst_le u) (norm_nonneg _) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The factorial majorant for successive integrations along a complex segment. -/
private theorem norm_le_factorial_of_segmentRecurrence (p : ℂ × ℂ) (R : ℝ)
    (F : ℕ → ℂ → ℂ × ℂ) {M : ℝ}
    (hzero : ∀ z, ‖z‖ ≤ R → ‖F 0 z‖ ≤ M)
    (hstep : ∀ n z, F (n + 1) z = z • ∫ s : ℝ in (0 : ℝ)..1,
      jetMap p ((s : ℂ) * z) (F n ((s : ℂ) * z))) :
    ∀ n z, ‖z‖ ≤ R → ‖F n z‖ ≤ M * (jetBound p R * ‖z‖) ^ n / n.factorial := by
  let C := jetBound p R
  have hC : 0 ≤ C := jetBound_nonneg _ _
  intro n
  induction n with
  | zero => simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] using hzero
  | succ n ih =>
    intro z hz
    rw [hstep, norm_smul]
    have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        ‖jetMap p ((s : ℂ) * z) (F n ((s : ℂ) * z))‖ ≤
          C * (M * (C * ‖z‖) ^ n / n.factorial) * s ^ n := by
      have hsz : ‖(s : ℂ) * z‖ = s * ‖z‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1]
      have hszR : ‖(s : ℂ) * z‖ ≤ R := by
        rw [hsz]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hz
      refine (norm_jetMap_le p hszR _).trans
        ((mul_le_mul_of_nonneg_left (ih _ hszR) hC).trans_eq ?_)
      rw [hsz, show C * (s * ‖z‖) = (C * ‖z‖) * s by ring, mul_pow]
      ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s : ℝ => jetMap p ((s : ℂ) * z) (F n ((s : ℂ) * z)))
      (g := fun s : ℝ => C * (M * (C * ‖z‖) ^ n / n.factorial) * s ^ n)
      (by norm_num : (0 : ℝ) ≤ 1) (Eventually.of_forall fun s hs => hb s (Ioc_subset_Icc_self hs))
      ((continuous_const.mul (continuous_id'.pow n)).intervalIntegrable (μ := volume) 0 1)
    refine (mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hsucc : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Factorial decay estimate for Picard increments. -/
private theorem norm_picardIncrement_le (u : ℂ × ℂ) (p : ℂ × ℂ) (R : ℝ)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖picardIncrement u n (p, z)‖ ≤ ‖u‖ * (jetBound p R * ‖z‖) ^ n / n.factorial :=
  norm_le_factorial_of_segmentRecurrence p R (fun n z => picardIncrement u n (p, z))
    (fun _ _ => le_rfl) (fun _ _ => rfl) n z hz

/-- Summability of the factorial majorant. -/
private theorem summable_factorialMajorant (M x : ℝ) :
    Summable (fun n : ℕ => M * x ^ n / n.factorial) := by
  simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial x).mul_left M

/-- Analyticity of the sum of Picard increments. -/
private theorem analyticAt_picardSum (u : ℂ × ℂ) (x : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (fun y => ∑' n, picardIncrement u n y) x := by
  have hd : DifferentiableOn ℂ (fun y => ∑' n, picardIncrement u n y) univ := by
    refine Complex.differentiableOn_tsum_of_locally_dominated isOpen_univ
      (fun n y _ => (analyticAt_picardIncrement u n y).differentiableAt.differentiableWithinAt) ?_
    intro y _
    let P := ‖y.1‖ + 1
    let R := ‖y.2‖ + 1
    let C := 1 + (2 * Real.exp (2 * R) + 1) * P
    let U : Set ((ℂ × ℂ) × ℂ) := {v | ‖v.1‖ < P ∧ ‖v.2‖ < R}
    have hU : IsOpen U := (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
    have hmem : y ∈ U := ⟨lt_add_one _, lt_add_one _⟩
    refine ⟨U, hU.mem_nhds hmem, fun n => ‖u‖ * (C * R) ^ n / n.factorial,
      summable_factorialMajorant _ _, fun n v hv => ?_⟩
    have hv₁ : ‖v.1‖ ≤ P := hv.1.le
    have hv₂ : ‖v.2‖ ≤ R := hv.2.le
    refine (norm_picardIncrement_le u v.1 R n hv₂).trans ?_
    have hC : jetBound v.1 R ≤ C := by dsimp [jetBound, C]; gcongr
    have hc₀ := jetBound_nonneg v.1 R
    change _ ≤ ‖u‖ * (C * R) ^ n / n.factorial
    gcongr
  exact hd.analyticOnNhd_of_finiteDimensional isOpen_univ x (mem_univ _)

/-- Continuity of the system applied to a jet. -/
private theorem continuous_jetMap_apply {x : Type*} [TopologicalSpace x]
    (p : ℂ × ℂ) {z : x → ℂ} {Y : x → ℂ × ℂ} (hz : Continuous z) (hY : Continuous Y) :
    Continuous (fun t => jetMap p (z t) (Y t)) := by
  simp only [jetMap_apply]
  exact hY.snd.prodMk
    ((((Complex.continuous_cos.comp (hz.const_mul 2)).const_mul _).sub continuous_const).mul hY.fst)

/-- The Picard series agrees with any Mathieu solution of the specified initial data. -/
private theorem eq_picardSum_of_isMathieuSolution {a q : ℂ} {W : ℂ → ℂ}
    (hW : IsMathieuSolution a q W) {u : ℂ × ℂ} (hu : (W 0, deriv W 0) = u) (z : ℂ) :
    (W z, deriv W z) = ∑' n, picardIncrement u n ((a, q), z) := by
  let p := (a, q)
  let Y (w : ℂ) := (W w, deriv W w)
  have hD (w : ℂ) : HasDerivAt Y (jetMap p w (Y w)) w :=
    (hW.differentiable w).hasDerivAt.prodMk (hW.hasDerivAt_deriv w)
  have hY : Continuous Y := continuous_iff_continuousAt.mpr fun w => (hD w).continuousAt
  have hE (w : ℂ) : Y w = u + w • ∫ s : ℝ in (0 : ℝ)..1,
      jetMap p ((s : ℂ) * w) (Y ((s : ℂ) * w)) := by
    have he (s : ℝ) : HasDerivAt (fun t : ℝ => Y ((t : ℂ) * w))
        (w • jetMap p ((s : ℂ) * w) (Y ((s : ℂ) * w))) s := by
      have hinner : HasDerivAt (fun t : ℂ => t * w) w (s : ℂ) := by
        simpa only [id, one_mul] using (hasDerivAt_id (s : ℂ)).mul_const w
      have h₁ := ((hW.differentiable ((s : ℂ) * w)).hasDerivAt.comp (s : ℂ) hinner).comp_ofReal
      have h₂ := ((hW.hasDerivAt_deriv ((s : ℂ) * w)).comp (s : ℂ) hinner).comp_ofReal
      simpa only [Y, p, jetMap_apply, Prod.smul_mk, smul_eq_mul, mul_comm w, Function.comp_def]
        using HasDerivAt.prodMk h₁ h₂
    have hi := (continuous_jetMap_apply p (continuous_ofReal.mul_const w)
      (hY.comp (continuous_ofReal.mul_const w))).intervalIntegrable (μ := volume) 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s) (hi.smul w)
    simp only [intervalIntegral.integral_smul, ofReal_one, ofReal_zero, one_mul, zero_mul] at h
    change w • _ = Y w - Y 0 at h
    rw [show Y 0 = u from hu] at h
    exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)
  let R (n : ℕ) (w : ℂ) := Y w - ∑ k ∈ Finset.range n, picardIncrement u k (p, w)
  have hstep (n : ℕ) (w : ℂ) : R (n + 1) w =
      w • ∫ s : ℝ in (0 : ℝ)..1, jetMap p ((s : ℂ) * w) (R n ((s : ℂ) * w)) := by
    have hA (s : ℝ) : jetMap p ((s : ℂ) * w) (R n ((s : ℂ) * w)) =
        jetMap p ((s : ℂ) * w) (Y ((s : ℂ) * w)) -
          ∑ k ∈ Finset.range n, jetMap p ((s : ℂ) * w)
            (picardIncrement u k (p, (s : ℂ) * w)) := by
      simp only [R, map_sub, map_sum]
    have hYI : IntervalIntegrable (fun s : ℝ => jetMap p ((s : ℂ) * w) (Y ((s : ℂ) * w)))
        volume 0 1 :=
      (continuous_jetMap_apply p (continuous_ofReal.mul_const w)
        (hY.comp (continuous_ofReal.mul_const w))).intervalIntegrable (μ := volume) 0 1
    have hFI (k : ℕ) (_ : k ∈ Finset.range n) : IntervalIntegrable
        (fun s : ℝ => jetMap p ((s : ℂ) * w) (picardIncrement u k (p, (s : ℂ) * w)))
        volume 0 1 := by
      refine (continuous_jetMap_apply p (continuous_ofReal.mul_const w) ?_).intervalIntegrable _ _
      exact (continuous_iff_continuousAt.mpr fun x =>
        (analyticAt_picardIncrement u k x).continuousAt).comp
          (continuous_const.prodMk (continuous_ofReal.mul_const w))
    simp_rw [hA]
    have hsum : IntervalIntegrable (fun s : ℝ => ∑ k ∈ Finset.range n,
        jetMap p ((s : ℂ) * w) (picardIncrement u k (p, (s : ℂ) * w))) volume 0 1 := by
      have heq : (∑ k ∈ Finset.range n, fun s : ℝ =>
          jetMap p ((s : ℂ) * w) (picardIncrement u k (p, (s : ℂ) * w))) =
          fun s : ℝ => ∑ k ∈ Finset.range n,
            jetMap p ((s : ℂ) * w) (picardIncrement u k (p, (s : ℂ) * w)) := by
        funext s
        simp only [Finset.sum_apply]
      rw [← heq]
      exact IntervalIntegrable.sum _ hFI
    rw [intervalIntegral.integral_sub hYI hsum,
      intervalIntegral.integral_finsetSum hFI, smul_sub, Finset.smul_sum]
    have hF (k : ℕ) : w • (∫ s : ℝ in (0 : ℝ)..1,
        jetMap p ((s : ℂ) * w) (picardIncrement u k (p, (s : ℂ) * w))) =
        picardIncrement u (k + 1) (p, w) := rfl
    simp_rw [hF]
    conv_rhs =>
      arg 1
      rw [← sub_eq_iff_eq_add.mpr ((hE w).trans (add_comm _ _))]
    dsimp only [R]
    rw [Finset.sum_range_succ']
    change Y w - (_ + u) = Y w - u - _
    abel
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ‖z‖).exists_bound_of_continuousOn hY.continuousOn
  have hbound (w : ℂ) (hw : ‖w‖ ≤ ‖z‖) : ‖R 0 w‖ ≤ M := by
    simpa only [R, Finset.range_zero, Finset.sum_empty, sub_zero] using
      hM w (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw)
  have hlim : Tendsto (fun n => R n z) atTop (𝓝 0) := by
    apply squeeze_zero_norm
      (fun n => norm_le_factorial_of_segmentRecurrence p ‖z‖ R hbound hstep n z le_rfl)
    exact (summable_factorialMajorant M (jetBound p ‖z‖ * ‖z‖)).tendsto_atTop_zero
  have hs : Summable (fun n => picardIncrement u n (p, z)) :=
    Summable.of_norm_bounded (summable_factorialMajorant _ _)
      (fun n => norm_picardIncrement_le u p ‖z‖ n le_rfl)
  have hlim' : Tendsto (fun n => R n z) atTop
      (𝓝 (Y z - ∑' k, picardIncrement u k (p, z))) :=
    tendsto_const_nhds.sub hs.hasSum.tendsto_sum_nat
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim' hlim)

/-- The value and argument derivative of the first fundamental solution are jointly analytic. -/
theorem analyticAt_mathieuWI_jet (x : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (fun y => (mathieuWI y.1.1 y.1.2 y.2, deriv (mathieuWI y.1.1 y.1.2) y.2)) x := by
  have he : (fun y : (ℂ × ℂ) × ℂ =>
      (mathieuWI y.1.1 y.1.2 y.2, deriv (mathieuWI y.1.1 y.1.2) y.2)) =
      fun y => ∑' n, picardIncrement (1, 0) n y := by
    funext y
    exact eq_picardSum_of_isMathieuSolution (isMathieuSolution_mathieuWI y.1.1 y.1.2)
      (by rw [mathieuWI_apply_zero, deriv_mathieuWI_apply_zero]) y.2
  rw [he]
  exact analyticAt_picardSum _ x

/-- The value and argument derivative of the second fundamental solution are jointly analytic. -/
theorem analyticAt_mathieuWII_jet (x : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (fun y => (mathieuWII y.1.1 y.1.2 y.2, deriv (mathieuWII y.1.1 y.1.2) y.2)) x := by
  have he : (fun y : (ℂ × ℂ) × ℂ =>
      (mathieuWII y.1.1 y.1.2 y.2, deriv (mathieuWII y.1.1 y.1.2) y.2)) =
      fun y => ∑' n, picardIncrement (0, 1) n y := by
    funext y
    exact eq_picardSum_of_isMathieuSolution (isMathieuSolution_mathieuWII y.1.1 y.1.2)
      (by rw [mathieuWII_apply_zero, deriv_mathieuWII_apply_zero]) y.2
  rw [he]
  exact analyticAt_picardSum _ x

end DLMF.Mathieu
