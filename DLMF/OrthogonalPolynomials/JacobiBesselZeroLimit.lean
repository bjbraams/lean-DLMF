/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMF.Bessel.DiniZeros
import DLMF.Bessel.SturmZeros
import DLMFMathlib.Analysis.Complex.RealZeroCounting
import DLMFMathlib.Analysis.ODE.AnalyticZeroUniqueness
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Jacobi zero angles converge to Bessel zeros

Andrews, Askey and Roy, *Special Functions*, Theorem 4.14.1, pp. 225–226. Counts below a zero encode
its increasing index,
so no competing global choice of a zero sequence is introduced.
The uniform Mehler–Heine limit and Hurwitz's theorem preserve finite positive-zero
counts. A fixed-rank zero-count argument then gives convergence of the indexed angles.
Jacobi zero simplicity follows from the ordinary-point analytic differential equation,
and normalized Bessel zero reality and simplicity are supplied by the Bessel API.
-/

public noncomputable section
open Complex Metric Set Filter
open scoped Topology Real Nat
namespace DLMF.OrthogonalPolynomials

open DLMF.Bessel DLMF.Hypergeometric

namespace JacobiBesselLimit

/-- A nontrivial Jacobi polynomial has simple zeros at the ordinary points of its equation. -/
theorem deriv_jacobiPolynomialP_ne_zero_of_eq_zero {α β : ℂ} (hα : -1 < α.re)
    (n : ℕ) {z : ℂ} (hz : z ^ 2 ≠ 1) (hzero : jacobiPolynomialP α β n z = 0) :
    deriv (jacobiPolynomialP α β n) z ≠ 0 := by
  let p : ℂ → ℂ := fun w => (β - α - (α + β + 2) * w) / (w ^ 2 - 1)
  let q : ℂ → ℂ := fun w => n * (n + α + β + 1) / (w ^ 2 - 1)
  have hd : AnalyticAt ℂ (fun w : ℂ => w ^ 2 - 1) z :=
    (analyticAt_id.fun_pow 2).fun_sub analyticAt_const
  have hp : AnalyticAt ℂ p z :=
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).fun_div hd
      (sub_ne_zero.mpr hz)
  have hq : AnalyticAt ℂ q z := analyticAt_const.fun_div hd (sub_ne_zero.mpr hz)
  have hode : ∀ᶠ w in 𝓝 z, deriv (deriv (jacobiPolynomialP α β n)) w =
      p w * deriv (jacobiPolynomialP α β n) w + q w * jacobiPolynomialP α β n w := by
    have hc : Continuous (fun w : ℂ => w ^ 2 - 1) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (sub_ne_zero.mpr hz)] with w hw
    have he := jacobi_differential_equation (β := β) hα n w
    dsimp only [p, q]
    field_simp [hw]
    linear_combination -he
  exact (analyticOnNhd_jacobiPolynomialP α β n).deriv_ne_zero_of_eq_zero_of_deriv_deriv_eq
    isPreconnected_univ ⟨1, mem_univ _, jacobiPolynomialP_one_ne_zero hα n⟩
    (mem_univ z) hp hq hode hzero

/-- Every zero of a Jacobi polynomial composed with the scaled cosine is real when its
Jacobi parameters are in the orthogonality range. -/
theorem im_eq_zero_of_jacobiPolynomialP_cos_eq_zero {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hzero : jacobiPolynomialP α β n (cos (z / n)) = 0) : z.im = 0 := by
  obtain ⟨x, -, hmem, hx⟩ := jacobiPolynomialP_zeros_Ioo hα hβ n
  obtain ⟨i, hi⟩ := (hx _).mp hzero
  have hc : cos (z / n) = cos (Real.arccos (x i) : ℂ) := by
    rw [← ofReal_cos, Real.cos_arccos (hmem i).1.le (hmem i).2.le]
    exact hi
  obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.mp hc
  · have him := congrArg Complex.im hk
    norm_num [add_im, mul_im] at him
    exact (div_eq_zero_iff).mp him.symm |>.resolve_right (Nat.cast_ne_zero.mpr hn.ne')
  · have him := congrArg Complex.im hk
    norm_num [sub_im, mul_im] at him
    exact him.resolve_right hn.ne'

/-- The scaled-cosine Jacobi zeros are simple, including the repeated periodic copies. -/
theorem deriv_jacobiPolynomialP_cos_ne_zero_of_eq_zero {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hzero : jacobiPolynomialP α β n (cos (z / n)) = 0) :
    deriv (fun w : ℂ => jacobiPolynomialP α β n (cos (w / n))) z ≠ 0 := by
  obtain ⟨x, -, hmem, hx⟩ := jacobiPolynomialP_zeros_Ioo hα hβ n
  obtain ⟨i, hi⟩ := (hx _).mp hzero
  have hsquare : cos (z / n) ^ 2 ≠ 1 := by
    rw [hi]
    intro he
    have heR : (x i) ^ 2 = 1 := by exact_mod_cast he
    nlinarith [mul_pos (sub_pos.mpr (hmem i).2) (by linarith [(hmem i).1] : 0 < x i + 1)]
  have hsin : sin (z / n) ≠ 0 := by
    intro hs
    have he := Complex.sin_sq_add_cos_sq (z / n)
    rw [hs, zero_pow (by decide), zero_add] at he
    exact hsquare he
  have hd : HasDerivAt (fun w : ℂ => cos (w / n)) (-(sin (z / n)) / n) z := by
    convert (Complex.hasDerivAt_cos (z / n)).comp z ((hasDerivAt_id z).div_const (n : ℂ))
      using 1
    · funext w
      dsimp only [Function.comp_def, id_eq]
    · ring
  have houter :=
    (analyticAt_jacobiPolynomialP (α : ℂ) β n (cos (z / n))).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun w : ℂ => jacobiPolynomialP α β n (cos (w / n)))
      (deriv (jacobiPolynomialP α β n) (cos (z / n)) * (-(sin (z / n)) / n)) z := by
    simpa only [Function.comp_def] using
      houter.comp_of_eq z hd rfl
  rw [hcomp.deriv]
  exact mul_ne_zero (deriv_jacobiPolynomialP_ne_zero_of_eq_zero (by simpa using hα) n
    hsquare hzero) (div_ne_zero (neg_ne_zero.mpr hsin) (Nat.cast_ne_zero.mpr hn.ne'))

end JacobiBesselLimit

open JacobiBesselLimit

/-- The kth Jacobi zero angle, multiplied by its degree, converges to the kth positive
Bessel zero. Andrews–Askey–Roy, Theorem 4.14.1; index zero denotes the first positive zero. -/
theorem tendsto_degree_mul_jacobi_zero_angle {alpha beta : ℝ}
    (halpha : -1 < alpha) (hbeta : -1 < beta) (k : ℕ) {theta : ℕ → ℝ}
    (htheta : ∀ n, k < n → theta n ∈ Ioo 0 Real.pi ∧
      jacobiPolynomialP alpha beta n (Real.cos (theta n)) = 0 ∧
      {t : ℝ | t ∈ Ioo 0 (theta n) ∧ jacobiPolynomialP alpha beta n (Real.cos t) = 0}.ncard = k)
    {j : ℝ} (hjpositive : 0 < j) (hjzero : Complex.besselJ alpha j = 0)
    (hjindex : {t : ℝ | t ∈ Ioo 0 j ∧ Complex.besselJ alpha t = 0}.ncard = k) :
    Tendsto (fun n : ℕ => (n : ℝ) * theta n) atTop (𝓝 j) := by
  let F : ℕ → ℂ → ℂ := fun n z => (Real.rpow (n : ℝ) (-alpha) : ℂ) *
    jacobiPolynomialP alpha beta n (cos (z / n))
  let g : ℂ → ℂ := fun z => regularizedHGFun ∅ {(alpha : ℂ) + 1} (-((z / 2) ^ 2))
  have ha : -1 < (alpha : ℂ).re := by simpa using halpha
  have hconv : TendstoLocallyUniformly F g atTop := by
    have hF : F = fun (n : ℕ) (z : ℂ) => (Real.rpow (n : ℝ) (-alpha) : ℂ) *
        jacobiExtended alpha beta n (cos (z / n)) := by
      funext n z
      rw [jacobiExtended_eq_jacobiPolynomialP ha]
    have hg : g = fun (z : ℂ) => regularizedHGFun ∅ {(alpha : ℂ) + 1} (-(z ^ 2) / 4) := by
      funext z
      dsimp only [g]
      congr 1
      ring
    rw [hF, hg]
    exact jacobiExtended_mehler_heine_uniform_cos alpha beta
  have hga : AnalyticOnNhd ℂ g univ := by
    intro z _
    exact (analyticAt_regularized0F1 ((alpha : ℂ) + 1) (-((z / 2) ^ 2))).comp_of_eq
      (((analyticAt_id.div_const (c := (2 : ℂ))).fun_pow 2).fun_neg) rfl
  have hg0 : g 0 ≠ 0 := by
    dsimp only [g]
    simp only [zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, regularizedHGFun_zero,
      regularizedHGFunCoeff_empty, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
      add_zero, one_mul, one_div]
    exact inv_ne_zero (Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hge : Function.Even g := by
    intro z
    dsimp only [g]
    congr 1
    ring
  have hgr (z : ℂ) (hz : g z = 0) : z.im = 0 := by
    by_cases h0 : z = 0
    · simp only [h0, zero_im]
    · exact im_eq_zero_of_normalized_besselJ_eq_zero halpha h0 hz
  have hgs (z : ℂ) (hz : g z = 0) : deriv g z ≠ 0 := by
    have h0 : z ≠ 0 := fun h0 => hg0 (h0 ▸ hz)
    exact DLMF.Bessel.deriv_normalized_besselJ_ne_zero_of_eq_zero (alpha : ℂ) h0 hz
  have hiff (x : ℝ) (hx : 0 < x) : g x = 0 ↔ Complex.besselJ alpha x = 0 := by
    rw [besselJ_eq_regularized, show -((x : ℂ) ^ 2 / 4) = -(((x : ℂ) / 2) ^ 2) by ring]
    exact (mul_eq_zero_iff_left (cpow_ne_zero_iff.mpr
      (Or.inl (div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero)))).symm
  have hgj : g j = 0 := (hiff j hjpositive).mpr hjzero
  have hindex : {x : ℝ | x ∈ Ioo 0 j ∧ g x = 0}.ncard = k := by
    have he : {x : ℝ | x ∈ Ioo 0 j ∧ g x = 0} =
        {x : ℝ | x ∈ Ioo 0 j ∧ Complex.besselJ alpha x = 0} := by
      ext x
      exact and_congr_right fun hx => hiff x hx.1
    rw [he]
    exact hjindex
  have hiso : ∃ δ > 0, ∀ x : ℝ, |x - j| < δ → g x = 0 → x = j := by
    have hc := (hga j (mem_univ _)).differentiableAt.hasDerivAt.eventually_ne
      (c := 0) (hgs j hgj)
    obtain ⟨δ, hδ, hδne⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hc)
    refine ⟨δ, hδ, fun x hx hxzero => ?_⟩
    by_contra hne
    exact hδne (by simpa only [Complex.dist_eq, ← ofReal_sub, norm_real,
      Real.norm_eq_abs] using hx) (by simpa using hne) hxzero
  have hFa (n : ℕ) : AnalyticOnNhd ℂ (F n) univ := by
    intro z _
    have hc : AnalyticAt ℂ (fun w : ℂ => cos (w / n)) z :=
      Complex.analyticAt_cos.comp_of_eq (analyticAt_id.div_const (c := (n : ℂ))) rfl
    exact analyticAt_const.mul ((analyticAt_jacobiPolynomialP (alpha : ℂ) beta n
      (cos (z / n))).comp_of_eq hc rfl)
  have hscale {n : ℕ} (hn : 0 < n) : (Real.rpow (n : ℝ) (-alpha) : ℂ) ≠ 0 := by
    apply ofReal_ne_zero.mpr
    rw [Real.rpow_eq_pow]
    exact (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  have hF0 {n : ℕ} (hn : 0 < n) : F n 0 ≠ 0 := by
    dsimp only [F]
    rw [zero_div, cos_zero]
    exact mul_ne_zero (hscale hn) (jacobiPolynomialP_one_ne_zero ha n)
  have hFe (n : ℕ) : Function.Even (F n) := by
    intro z
    dsimp only [F]
    rw [neg_div, cos_neg]
  have hFr {n : ℕ} (hn : 0 < n) (z : ℂ) (hz : F n z = 0) : z.im = 0 := by
    exact im_eq_zero_of_jacobiPolynomialP_cos_eq_zero halpha hbeta hn
      ((mul_eq_zero.mp hz).resolve_left (hscale hn))
  have hFs {n : ℕ} (hn : 0 < n) (z : ℂ) (hz : F n z = 0) : deriv (F n) z ≠ 0 := by
    have hJ : jacobiPolynomialP alpha beta n (cos (z / n)) = 0 :=
      (mul_eq_zero.mp hz).resolve_left (hscale hn)
    dsimp only [F]
    rw [deriv_const_mul_field]
    exact mul_ne_zero (hscale hn)
      (deriv_jacobiPolynomialP_cos_ne_zero_of_eq_zero halpha hbeta hn hJ)
  have hcount (r : ℝ) (hr : 0 < r) (hgr0 : g r ≠ 0) :
      ∀ᶠ n : ℕ in atTop, {x : ℝ | x ∈ Ioo 0 r ∧ F n x = 0}.ncard =
        {x : ℝ | x ∈ Ioo 0 r ∧ g x = 0}.ncard :=
    Complex.eventually_ncard_Ioo_eq_of_tendstoLocallyUniformly hr hga hg0 hge hgr hgs hgr0
      (Eventually.of_forall hFa) ((eventually_gt_atTop 0).mono fun n hn => hF0 hn)
      (Eventually.of_forall hFe) ((eventually_gt_atTop 0).mono fun n hn => hFr hn)
      ((eventually_gt_atTop 0).mono fun n hn => hFs hn) hconv
  apply Filter.tendsto_of_eventually_ncard_Ioo_eq (F := fun n x => F n x) (g := fun x => g x)
    hjpositive hgj (Complex.finite_setOf_Ioo_and_eq_zero hga hg0 j) hindex hiso
    ((eventually_gt_atTop 0).mono fun n hn r =>
      Complex.finite_setOf_Ioo_and_eq_zero (hFa n) (hF0 hn) r) hcount
  filter_upwards [eventually_gt_atTop k] with n hn
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨hθ, hθzero, hθindex⟩ := htheta n hn
  have hcos (x : ℝ) : cos ((x : ℂ) / n) = (Real.cos (x / (n : ℝ)) : ℂ) := by
    rw [ofReal_cos, ofReal_div, ofReal_natCast]
  have heval (x : ℝ) : F n x = 0 ↔
      jacobiPolynomialP alpha beta n (Real.cos (x / (n : ℝ))) = 0 := by
    dsimp only [F]
    rw [hcos]
    exact mul_eq_zero_iff_left (hscale hn0)
  have hmul (t : ℝ) : (n : ℝ) * t / n = t := by field_simp [hnR.ne']
  refine ⟨mul_pos hnR hθ.1, ?_, ?_⟩
  · exact (heval _).mpr (by rw [hmul]; exact hθzero)
  · have hset : {x : ℝ | x ∈ Ioo 0 ((n : ℝ) * theta n) ∧ F n x = 0} =
        (fun t : ℝ => (n : ℝ) * t) ''
          {t : ℝ | t ∈ Ioo 0 (theta n) ∧
            jacobiPolynomialP alpha beta n (Real.cos t) = 0} := by
      ext x
      constructor
      · rintro ⟨⟨hx0, hxθ⟩, hxF⟩
        refine ⟨x / n, ⟨⟨div_pos hx0 hnR, (div_lt_iff₀ hnR).mpr ?_⟩,
          (heval x).mp hxF⟩, ?_⟩
        · simpa only [mul_comm] using hxθ
        · field_simp [hnR.ne']
      · rintro ⟨t, ⟨⟨ht0, htθ⟩, htzero⟩, rfl⟩
        exact ⟨⟨mul_pos hnR ht0, mul_lt_mul_of_pos_left htθ hnR⟩,
          (heval _).mpr (by rw [hmul]; exact htzero)⟩
    have hinj : Function.Injective (fun t : ℝ => (n : ℝ) * t) :=
      fun _ _ he => mul_left_cancel₀ hnR.ne' he
    rw [hset, Set.ncard_image_of_injective _ hinj, hθindex]

end DLMF.OrthogonalPolynomials
