/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Analytic tools for zonal harmonics

General facts used by the zonal-harmonic developments in `HarmonicDecomposition` (Funk–Hecke,
reproducing kernels and the addition theorem in dimension `n ≥ 3`) and, through them, by the
three-dimensional corollaries in `ZonalTools`. None of them involves Gegenbauer or Legendre
polynomials.

## Main results

* `eq_zero_of_forall_hasSum_pow_mul_eq_zero`: a power series with coefficients of linear growth
  that vanishes on `(-1/2, 1/2)` has zero coefficients.
* `ballPoissonIntegral_eq_of_harmonicOnNhd`: the Poisson extension of the boundary values of a
  function harmonic on the unit ball and continuous on its closure is the function itself
  (adapted from the Tau Ceti contributors' unit-ball Dirichlet theorem).
* `integrable_zonal`, `eq_zero_of_integral_toSphere_eq_zero`: integrability of continuous
  functions on the unit sphere and the vanishing of a continuous nonnegative function with zero
  surface integral.
* `ZonalDimension.exists_polynomial_norm_sub_le`: complex Weierstrass approximation on `[-1, 1]`.
* `ZonalDimension.eq_zero_of_forall_norm_le_mul`: `‖a‖ ≤ ε C` for all `ε > 0` forces `a = 0`.
-/

public noncomputable section

open Complex MeasureTheory Metric Set Filter InnerProductSpace
open scoped Real Topology

namespace DLMF.SphericalHarmonics

/-- Uniqueness of coefficients: a power series with coefficients of linear growth that vanishes
on `(-1/2, 1/2)` has zero coefficients. -/
theorem eq_zero_of_forall_hasSum_pow_mul_eq_zero (b : ℕ → ℂ) (C : ℝ)
    (hb : ∀ n, ‖b n‖ ≤ C * (n + 1))
    (h : ∀ r : ℝ, |r| < 1 / 2 → HasSum (fun n => (r : ℂ) ^ n * b n) 0) (n : ℕ) : b n = 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℂ :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (b n)
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0); simpa using this
  have hrad : ((1 / 2 : NNReal) : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound C fun n => ?_
    simp only [p, ContinuousMultilinearMap.norm_mkPiRing, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    have h2 : ((n : ℝ) + 1) ≤ 2 ^ n := by
      have := Nat.lt_two_pow_self (n := n)
      exact_mod_cast this
    calc ‖b n‖ * (1 / 2 : ℝ) ^ n ≤ C * (n + 1) * (1 / 2) ^ n := by gcongr; exact hb n
      _ ≤ C * 2 ^ n * (1 / 2) ^ n := by gcongr
      _ = C := by rw [mul_assoc, ← mul_pow]; norm_num
  have hpos : 0 < p.radius := lt_of_lt_of_le (by norm_num) hrad
  have hp : HasFPowerSeriesAt p.sum p 0 := (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt
  have hzero : p.sum =ᶠ[𝓝 0] 0 := by
    have : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [this] with r hr
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    simp only [FormalMultilinearSeries.sum, p, ContinuousMultilinearMap.mkPiRing_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.zero_apply]
    have := (h r hr).tsum_eq
    rw [← this]
    congr 1; funext n
    rw [Complex.real_smul]; push_cast; rfl
  have h0 := hp.eq_zero_of_eventually hzero
  have := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℂ => q n (fun _ => 1)) h0
  simpa [p] using this

/-- The Poisson extension of harmonic boundary data is the original function; adapted from the
Tau Ceti contributors' unit-ball Dirichlet theorem. -/
theorem ballPoissonIntegral_eq_of_harmonicOnNhd {n : ℕ} (hn : n ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HarmonicOnNhd f (ball 0 1)) (hcont : ContinuousOn f (closedBall 0 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    TauCeti.ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => f y) x =
      f x := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y => f y
  have hg : Continuous g := (hcont.mono sphere_subset_closedBall).comp_continuous
    continuous_subtype_val (fun y => y.2)
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
    if hz : z ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 then g ⟨z, hz⟩
    else TauCeti.ballPoissonIntegral g z
  have hball : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, z ∉ sphere 0 1 := fun z hz hs =>
    (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs)
  have hu : EqOn u (TauCeti.ballPoissonIntegral g) (ball 0 1) :=
    fun z hz => dite_eq_right (hball z hz)
  have hP : HarmonicOnNhd (TauCeti.ballPoissonIntegral g) (ball 0 1) :=
    (TauCeti.harmonicOnNhd_ballPoissonIntegral (g := g)).mono hball
  have huP : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      u =ᶠ[𝓝 z] TauCeti.ballPoissonIntegral g :=
    fun z hz => Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hu
  have hhu : HarmonicOnNhd u (ball 0 1) :=
    fun z hz => (harmonicAt_congr_nhds (huP z hz)).2 (hP z hz)
  have hcu : ContinuousOn u (closedBall 0 1) := by
    rw [← ball_union_sphere]
    intro z hz
    rcases hz with hz | hz
    · exact ((hP z hz).1.continuousAt.congr (huP z hz).symm).continuousWithinAt
    · have huz : u z = g ⟨z, hz⟩ := dite_eq_left hz
      refine continuousWithinAt_union.2 ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, huz]
        exact (TauCeti.tendsto_ballPoissonIntegral hg ⟨z, hz⟩).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => (hu hy).symm)
      · have hres : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).domRestrict u = g :=
          funext fun y => dite_eq_left y.2
        exact (continuousOn_iff_continuous_domRestrict.2 (hres ▸ hg)) z hz
  have he : EqOn u f (closedBall 0 1) :=
    TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall _ _) hcu hcont
      (by simpa only [interior_closedBall _ one_ne_zero] using hhu)
      (by simpa only [interior_closedBall _ one_ne_zero] using hf) (by
        intro z hz
        have hz' : z ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          simpa only [frontier_closedBall _ one_ne_zero] using hz
        exact dite_eq_left hz')
  exact (hu (mem_ball_zero_iff.mpr hx)).symm.trans
    (he (mem_closedBall_zero_iff.mpr hx.le))

/-- The coordinate dot product is the Euclidean inner product. -/
theorem sum_mul_eq_inner {n : ℕ} (ξ y : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ξ i * y i = inner ℝ ξ y := by
  simp [PiLp.inner_apply, mul_comm]

/-- On the unit sphere of `ℝⁿ`, the coordinate dot product satisfies `|ξ · y| ≤ 1`. -/
theorem ZonalDimension.abs_sum_mul_le_one {n : ℕ}
    (ξ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |∑ i, ξ.val i * y.val i| ≤ 1 := by
  rw [sum_mul_eq_inner]
  have := abs_real_inner_le_norm ξ.val y.val
  rwa [norm_eq_of_mem_sphere ξ, norm_eq_of_mem_sphere y, mul_one] at this

/-- Continuous functions on the unit sphere of `ℝⁿ` are integrable. -/
theorem integrable_zonal {n : ℕ} {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg : Continuous g) :
    Integrable g (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A continuous nonnegative function on the unit sphere of `ℝⁿ` with zero integral vanishes. -/
theorem eq_zero_of_integral_toSphere_eq_zero {n : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g) (h0 : 0 ≤ g)
    (hint : ∫ y, g y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0) (y) :
    g y = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg h0 (integrable_zonal hg)).mp hint
  have h2 := (Continuous.ae_eq_iff_eq (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    hg continuous_const).mp h1
  exact congrFun h2 y

/-- A coordinate vector with unit sum of squares, as a point of the unit sphere. -/
theorem ZonalDimension.toLp_mem_sphere {n : ℕ} {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) :
    (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) ∈ Metric.sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, hv, Real.sqrt_one]

/-- Complex Weierstrass approximation on `[-1,1]`: a continuous `f : ℝ → ℂ` is within `2ε` of a
complex polynomial, uniformly on `[-1,1]`. -/
theorem ZonalDimension.exists_polynomial_norm_sub_le {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1) 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : Polynomial ℂ, ∀ s ∈ Icc (-1 : ℝ) 1, ‖f s - Q.eval (s : ℂ)‖ ≤ 2 * ε := by
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun s => (f s).re)
    (Complex.continuous_re.comp_continuousOn hf) ε hε
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun s => (f s).im)
    (Complex.continuous_im.comp_continuousOn hf) ε hε
  set Q : Polynomial ℂ := p₁.map Complex.ofRealHom +
    Polynomial.C Complex.I * p₂.map Complex.ofRealHom with hQ
  have hQe : ∀ s : ℝ,
      Q.eval (s : ℂ) = ((p₁.eval s : ℝ) : ℂ) + Complex.I * ((p₂.eval s : ℝ) : ℂ) := by
    intro s
    simp only [hQ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map]
    rw [show (s : ℂ) = Complex.ofRealHom s from rfl, Polynomial.eval₂_at_apply,
      Polynomial.eval₂_at_apply]
    rfl
  refine ⟨Q, fun s hs => ?_⟩
  rw [hQe s]
  have hre := hp₁ s hs
  have him := hp₂ s hs
  have hfs : f s = ((f s).re : ℂ) + Complex.I * ((f s).im : ℂ) := by
    rw [mul_comm]; exact (Complex.re_add_im (f s)).symm
  rw [hfs]
  have : ((f s).re : ℂ) + Complex.I * ((f s).im : ℂ) -
      (((p₁.eval s : ℝ) : ℂ) + Complex.I * ((p₂.eval s : ℝ) : ℂ)) =
      (((f s).re - p₁.eval s : ℝ) : ℂ) + Complex.I * (((f s).im - p₂.eval s : ℝ) : ℂ) := by
    push_cast; ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_sub_comm (f s).im]
  linarith

/-- A complex number with `‖a‖ ≤ ε C` for every `ε > 0` is zero. -/
theorem ZonalDimension.eq_zero_of_forall_norm_le_mul {a : ℂ} (C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ‖a‖ ≤ ε * C) : a = 0 := by
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ => ?_)
  calc ‖a‖ ≤ δ / (|C| + 1) * C := h _ (by positivity)
    _ ≤ δ / (|C| + 1) * (|C| + 1) := by gcongr; linarith [le_abs_self C]
    _ = 0 + δ := by field_simp; ring

end DLMF.SphericalHarmonics
