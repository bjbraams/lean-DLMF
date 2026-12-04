/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DLMF.QSeries.Basic.Calculus
public import DLMF.QSeries.Basic.Pochhammer
import DLMF.QSeries.QCalculus
import DLMF.QSeries.Basic.CalculusProperties
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DLMF.QSeries.Pochhammer
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Jackson integration by parts and classical q limits

Andrews, Askey and Roy, *Special Functions*, §§10.1–10.2. Endpoint-series
summability is explicit in integration by parts; no Jackson derivative at zero
is required. Infinite-product quotients retain the principal complex power.
-/

public section

open Filter
open scoped Topology Classical

noncomputable section

namespace DLMF.QSeries

/-- Jackson integration by parts between nonnegative real endpoints.
Andrews–Askey–Roy, *Special Functions*, §10.1. -/
theorem jacksonIntegral_integration_by_parts {q a b : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (ha : 0 ≤ a) (hab : a < b)
    (f g : ℂ → ℂ) (hf : ContinuousAt (fun x : ℝ => f x) 0)
    (hg : ContinuousAt (fun x : ℝ => g x) 0)
    (hsum : ∀ c ∈ ({a, b} : Finset ℝ), 0 < c →
      Summable (fun j : ℕ => q ^ j *
        (‖f (c * q ^ j) * qDeriv q g (c * q ^ j)‖ +
          ‖g (c * q ^ (j + 1)) * qDeriv q f (c * q ^ j)‖))) :
    jacksonIntegral q b (fun x => f x * qDeriv q g x) -
        jacksonIntegral q a (fun x => f x * qDeriv q g x) =
      f b * g b - f a * g a -
        (jacksonIntegral q b (fun x => g (q * x) * qDeriv q f x) -
          jacksonIntegral q a (fun x => g (q * x) * qDeriv q f x)) := by
  let U (x : ℂ) := f x * qDeriv q g x
  let V (x : ℂ) := g ((q : ℂ) * x) * qDeriv q f x
  have hq₀' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀.ne'
  have hq₁' : (q : ℂ) ≠ 1 := by exact_mod_cast hq₁.ne
  have hb : 0 ≤ b := ha.trans hab.le
  have he (c : ℝ) (hc : c ∈ ({a, b} : Finset ℝ)) (hc₀ : 0 ≤ c) :
      jacksonIntegral q c U + jacksonIntegral q c V = f c * g c - f 0 * g 0 := by
    rcases hc₀.eq_or_lt with hzero | hc₀
    · simp [← hzero, jacksonIntegral]
    have hmaj := hsum c hc hc₀
    have hU : Summable fun j : ℕ => U ((c : ℂ) * q ^ j) * (q : ℂ) ^ j := by
      refine hmaj.of_norm_bounded fun j => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
      simp only [U, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      have hnonneg := norm_nonneg (g (↑(c * q ^ (j + 1))) * qDeriv q f (↑(c * q ^ j)))
      calc
        _ = q ^ j * ‖f (↑(c * q ^ j)) * qDeriv q g (↑(c * q ^ j))‖ := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg)
          (pow_nonneg hq₀.le j)
    have hV : Summable fun j : ℕ => V ((c : ℂ) * q ^ j) * (q : ℂ) ^ j := by
      refine hmaj.of_norm_bounded fun j => ?_
      have hshift : q * (c * q ^ j) = c * q ^ (j + 1) := by
        rw [pow_succ]
        ring
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
      simp only [V, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hshift]
      calc
        _ = q ^ j * ‖g (↑(c * q ^ (j + 1))) * qDeriv q f (↑(c * q ^ j))‖ := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
          (pow_nonneg hq₀.le j)
    have hgrid : Tendsto (fun j : ℕ => c * q ^ j) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).const_mul c
    have hlim : Tendsto (fun j : ℕ => f ((c : ℂ) * q ^ j) * g ((c : ℂ) * q ^ j))
        atTop (𝓝 (f 0 * g 0)) := by
      simpa only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_zero] using (hf.tendsto.comp hgrid).mul (hg.tendsto.comp hgrid)
    have hterm (x : ℂ) : qDeriv q (fun z => f z * g z) x = U x + V x := by
      have hfun : (fun z => f z * g z) = fun z => g z * f z :=
        funext fun _ => mul_comm _ _
      rw [hfun, qDeriv_mul]
      simp only [U, V, mul_comm (qDeriv q g x)]
    have hj := jacksonIntegral_qDeriv_of_tendsto (f := fun z => f z * g z)
      hq₁' hq₀' (Complex.ofReal_ne_zero.mpr hc₀.ne') hlim
      ((hU.add hV).congr fun j => by simp only [hterm, add_mul])
    simp_rw [jacksonIntegral, hterm, add_mul, hU.tsum_add hV, mul_add] at hj
    exact hj
  have hea := he a (by simp) ha
  have heb := he b (by simp) hb
  change jacksonIntegral q b U - jacksonIntegral q a U =
    f b * g b - f a * g a - (jacksonIntegral q b V - jacksonIntegral q a V)
  linear_combination heb - hea

section RiemannSum

open MeasureTheory Set

/-- One cell of a Riemann sum: if `F` is continuous on `[0, a]` and oscillates by at most `η`
over distances at most `δ`, then for `0 ≤ u ≤ v ≤ a` with `v - u ≤ δ`,
`‖F(v)(v - u) - ∫ᵤᵛ F‖ ≤ η (v - u)`. -/
theorem norm_mul_sub_integral_le {F : ℝ → ℂ} {a u v δ η : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ a) (hvu : v - u ≤ δ) (hF : ContinuousOn F (Icc 0 a))
    (hη : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, dist x y ≤ δ → dist (F x) (F y) ≤ η) :
    ‖F v * ((v - u : ℝ) : ℂ) - ∫ y in u..v, F y‖ ≤ η * (v - u) := by
  have hvmem : v ∈ Icc 0 a := ⟨hu.trans huv, hv⟩
  have hconst : F v * ((v - u : ℝ) : ℂ) = ∫ _ in u..v, F v := by
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_comm]
  rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
    ((hF.mono (uIcc_subset_Icc ⟨hu, huv.trans hv⟩ hvmem)).intervalIntegrable)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr huv)])
  rw [uIoc_of_le huv] at hy
  rw [← dist_eq_norm]
  refine hη _ hvmem _ ⟨hu.trans hy.1.le, hy.2.trans hv⟩ ?_
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.2])]
  linarith [hy.1]

/-- The geometric Riemann sum behind the Jackson integral: for `0 < q < 1`, `a > 0` and `F`
continuous on `[0, a]` with oscillation at most `η` over distances at most `a(1 - q)`,
`‖a(1 - q) ∑ₙ F(a qⁿ) qⁿ - ∫₀ᵃ F‖ ≤ η a`. -/
theorem norm_geometricRiemannSum_sub_integral_le {F : ℝ → ℂ} {a q η : ℝ} (ha : 0 < a)
    (hq0 : 0 < q) (hq1 : q < 1) (hF : ContinuousOn F (Icc 0 a))
    (hη : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, dist x y ≤ a * (1 - q) → dist (F x) (F y) ≤ η) :
    ‖(a : ℂ) * (1 - q) * ∑' n : ℕ, F (a * q ^ n) * (q : ℂ) ^ n - ∫ x in (0 : ℝ)..a, F x‖ ≤
      η * a := by
  set x : ℕ → ℝ := fun n => a * q ^ n
  have hxmem (n : ℕ) : x n ∈ Icc 0 a :=
    ⟨by positivity, mul_le_of_le_one_right ha.le (pow_le_one₀ hq0.le hq1.le)⟩
  have hdiff (n : ℕ) : x n - x (n + 1) = a * (1 - q) * q ^ n := by simp only [x]; ring
  have hdiff0 (n : ℕ) : 0 ≤ x n - x (n + 1) := by
    rw [hdiff]; exact mul_nonneg (mul_nonneg ha.le (by linarith)) (by positivity)
  set t : ℕ → ℂ := fun n => F (x n) * ((x n - x (n + 1) : ℝ) : ℂ)
  have hsum_eq : (a : ℂ) * (1 - q) * ∑' n : ℕ, F (a * q ^ n) * (q : ℂ) ^ n = ∑' n, t n := by
    rw [← tsum_mul_left]
    congr 1; funext n
    simp only [t, hdiff, x]; push_cast; ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hts : Summable t := by
    have hg : Summable (fun n : ℕ => M * (a * (1 - q)) * q ^ n) :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left _
    refine Summable.of_norm_bounded hg fun n => ?_
    simp only [t]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdiff0 n), hdiff, mul_assoc M]
    exact mul_le_mul_of_nonneg_right (hM _ (hxmem n)) (hdiff n ▸ hdiff0 n)
  have hint (u v : ℝ) (hu : u ∈ Icc 0 a) (hv : v ∈ Icc 0 a) : IntervalIntegrable F volume u v :=
    (hF.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hd (n : ℕ) : ‖t n - ∫ y in x (n + 1)..x n, F y‖ ≤ η * (x n - x (n + 1)) := by
    refine norm_mul_sub_integral_le (hxmem _).1 (by linarith [hdiff0 n]) (hxmem n).2 ?_ hF hη
    rw [hdiff]
    exact mul_le_of_le_one_right (mul_nonneg ha.le (by linarith)) (pow_le_one₀ hq0.le hq1.le)
  have hpartial (N : ℕ) : ∑ n ∈ Finset.range N, t n - ∫ y in x N..a, F y =
      ∑ n ∈ Finset.range N, (t n - ∫ y in x (n + 1)..x n, F y) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F) (a := x)
      (n := N) fun k _ => hint _ _ (hxmem k) (hxmem (k + 1))
    rw [intervalIntegral.integral_symm, show a = x 0 by simp [x], ← this,
      ← Finset.sum_neg_distrib]
    congr 1; funext k
    rw [intervalIntegral.integral_symm, neg_neg]
  have hbound (N : ℕ) : ‖∑ n ∈ Finset.range N, t n - ∫ y in x N..a, F y‖ ≤ η * a := by
    rw [hpartial]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hd n).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_range_sub' x N]
    have hη0 : 0 ≤ η := le_trans dist_nonneg (hη a ⟨ha.le, le_rfl⟩ a ⟨ha.le, le_rfl⟩
      (by rw [dist_self]; exact mul_nonneg ha.le (by linarith)))
    exact mul_le_mul_of_nonneg_left (by simp only [x, pow_zero, mul_one]; linarith [(hxmem N).1])
      hη0
  have hxlim : Tendsto x atTop (𝓝[Icc 0 a] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hxmem⟩
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul a
  have hprim : ContinuousWithinAt (fun u => ∫ y in u..a, F y) (Icc 0 a) 0 := by
    have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (a := 0) (b := a)
      (f := F) (by rw [uIcc_of_le ha.le]; exact hF.integrableOn_Icc)
    rw [uIcc_of_le ha.le] at this
    exact this 0 ⟨le_rfl, ha.le⟩
  have hlim : Tendsto (fun N => ∑ n ∈ Finset.range N, t n - ∫ y in x N..a, F y) atTop
      (𝓝 (∑' n, t n - ∫ y in (0 : ℝ)..a, F y)) :=
    hts.hasSum.tendsto_sum_nat.sub (hprim.tendsto.comp hxlim)
  rw [hsum_eq]
  exact le_of_tendsto' hlim.norm hbound

end RiemannSum

/-- Jackson integrals of continuous functions tend to ordinary integrals as q tends to one.
Andrews–Askey–Roy, *Special Functions*, §10.1. -/
theorem tendsto_jacksonIntegral_one {a : ℝ} (ha : 0 ≤ a) (f : ℂ → ℂ)
    (hf : ContinuousOn (fun x : ℝ => f x) (Set.Icc 0 a)) :
    Tendsto (fun q : ℝ => jacksonIntegral q a f) (𝓝[<] 1)
      (𝓝 (∫ x : ℝ in (0 : ℝ)..a, f x)) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [jacksonIntegral]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / (2 * a)) (by positivity)
  refine ⟨min 1 (δ₀ / a), by positivity, fun q hq hdist => ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hq)] at hdist
  have hq0 : 0 < q := by linarith [min_le_left 1 (δ₀ / a)]
  have hmesh : a * (1 - q) ≤ δ₀ := by
    have := (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [lt_div_iff₀ ha] at this
    linarith
  have key := norm_geometricRiemannSum_sub_integral_le (F := fun x : ℝ => f x) ha hq0 hq hf
    (η := ε / (2 * a)) fun x hx y hy hxy => hδ x hx y hy (hxy.trans hmesh)
  rw [dist_eq_norm, jacksonIntegral_def]
  refine lt_of_le_of_lt (le_of_eq_of_le ?_ key) ?_
  · push_cast; rfl
  · rw [div_mul_eq_mul_div, mul_comm 2 a, ← div_div, mul_div_cancel_right₀ _ ha.ne']; linarith

namespace ProductRatio

open Finset

/-- The real factor `q^μ (1 - q^{j-α})/(1 - q^{j+1})` of the `q`-binomial coefficients of the
product ratio `(q^λ z;q)_∞/(q^μ z;q)_∞`, with `α = μ - λ`. -/
@[expose]
noncomputable def factor (α μ q : ℝ) (j : ℕ) : ℝ :=
  q ^ μ * (1 - q ^ ((j : ℝ) - α)) / (1 - q ^ ((j : ℝ) + 1))

/-- The defining formula of `factor`. -/
theorem factor_def (α μ q : ℝ) (j : ℕ) :
    factor α μ q j = q ^ μ * (1 - q ^ ((j : ℝ) - α)) / (1 - q ^ ((j : ℝ) + 1)) := rfl

/-- The `q`-binomial expansion of the product ratio on the closed unit disk:
`(q^λ z;q)_∞/(q^μ z;q)_∞ = ∑ₙ (∏_{j<n} factor) zⁿ` for `μ > 0`, `0 < q < 1`, `‖z‖ ≤ 1`. -/
theorem hasSum_ratio {lam mu q : ℝ} (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => ((∏ j ∈ range n, factor (mu - lam) mu q j : ℝ) : ℂ) * z ^ n)
      (qPochhammerInf (((q ^ lam : ℝ) : ℂ) * z) q /
        qPochhammerInf (((q ^ mu : ℝ) : ℂ) * z) q) := by
  have hqn : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  set x : ℂ := ((q ^ mu : ℝ) : ℂ) * z
  have hx : ‖x‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc q ^ mu * ‖z‖ ≤ q ^ mu * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact Real.rpow_lt_one hq0.le hq1 hmu
  set a : ℂ := ((q ^ (lam - mu) : ℝ) : ℂ)
  have hax : a * x = ((q ^ lam : ℝ) : ℂ) * z := by
    simp only [a, x, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hq0, sub_add_cancel]
  have hs := summable_q_binomial_series (a := a) hqn hx
  have he := q_binomial_theorem (a := a) hqn hx
  rw [hax] at he
  rw [he]
  convert hs.hasSum using 2 with n
  rw [qPochhammer_eq_prod, qPochhammer_eq_prod, mul_pow, ← mul_assoc]
  congr 1
  rw [← card_range n, ← prod_const, card_range, ← prod_div_distrib, ← prod_mul_distrib,
    Complex.ofReal_prod]
  refine prod_congr rfl fun j _ => ?_
  have h1 : (q : ℂ) ^ j = ((q ^ (j : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_natCast]; push_cast; rfl
  have h2 : a * (q : ℂ) ^ j = ((q ^ ((j : ℝ) - (mu - lam)) : ℝ) : ℂ) := by
    rw [h1, ← Complex.ofReal_mul, ← Real.rpow_add hq0]; congr 2; ring
  have h3 : (q : ℂ) * (q : ℂ) ^ j = ((q ^ ((j : ℝ) + 1) : ℝ) : ℂ) := by
    rw [h1, ← Complex.ofReal_mul, Real.rpow_add hq0, Real.rpow_one, mul_comm]
  rw [h2, h3, factor]
  push_cast
  ring

/-- The slope of `x ↦ x^s` at `1`: `(q^s - 1)/(q - 1) → s` as `q → 1⁻`. -/
theorem tendsto_rpow_sub_one_div (s : ℝ) :
    Tendsto (fun q : ℝ => (q ^ s - 1) / (q - 1)) (𝓝[<] 1) (𝓝 s) := by
  have h := (Real.hasDerivAt_rpow_const (x := 1) (p := s) (Or.inl one_ne_zero))
  rw [hasDerivAt_iff_tendsto_slope] at h
  simp only [Real.one_rpow, mul_one] at h
  refine (h.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)).congr fun q => ?_
  rw [slope_def_field, Real.one_rpow]

/-- Each factor tends to `(j - α)/(j + 1)` as `q → 1⁻`. -/
theorem tendsto_factor (α μ : ℝ) (j : ℕ) :
    Tendsto (fun q => factor α μ q j) (𝓝[<] 1) (𝓝 (((j : ℝ) - α) / ((j : ℝ) + 1))) := by
  have hmu : Tendsto (fun q : ℝ => q ^ μ) (𝓝[<] 1) (𝓝 1) := by
    have := (Real.continuousAt_rpow_const 1 μ (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ht : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hlim := (hmu.mul ((tendsto_rpow_sub_one_div ((j : ℝ) - α)).div
    (tendsto_rpow_sub_one_div ((j : ℝ) + 1)) ht))
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq)
  simp only [factor, Pi.div_apply]
  rw [div_div_div_cancel_right₀ hq1, mul_div_assoc, ← neg_sub (q ^ ((j : ℝ) - α)),
    ← neg_sub (q ^ ((j : ℝ) + 1)), neg_div_neg_eq]

/-- `sinh x / x` is nondecreasing on `[0, ∞)`: `b sinh a ≤ a sinh b` for `0 ≤ a ≤ b`. -/
theorem mul_sinh_le_mul_sinh {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * Real.sinh a ≤ a * Real.sinh b := by
  have hconv : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
    have hd : deriv Real.sinh = Real.cosh := funext fun x => (Real.hasDerivAt_sinh x).deriv
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
      (fun x _ => (Real.hasDerivAt_sinh x).differentiableAt.differentiableWithinAt) ?_
    rw [hd, interior_Ici]
    intro x hx y hy hxy
    rw [Real.cosh_le_cosh, abs_of_pos hx, abs_of_pos hy]
    exact hxy
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hb : 0 < b := ha.trans_le hab
  have h1 : 0 ≤ 1 - a / b := by rw [sub_nonneg, div_le_one hb]; exact hab
  have h2 : 0 ≤ a / b := by positivity
  have h := hconv.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb.le) h1 h2 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero] at h
  rw [div_mul_cancel₀ a hb.ne'] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hb] at h
  linarith

/-- For `j ≥ α ≥ 0`, `μ ≥ (1 + α)/2` and `0 < q < 1`, the factor lies in `[0, (j - α)/(j + 1)]`. -/
theorem factor_mem_Icc {α μ q : ℝ} {j : ℕ} (hα : 0 ≤ α) (hj : α ≤ j) (hμ : (1 + α) / 2 ≤ μ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ factor α μ q j ∧ factor α μ q j ≤ ((j : ℝ) - α) / ((j : ℝ) + 1) := by
  set s : ℝ := (j : ℝ) - α
  set t : ℝ := (j : ℝ) + 1
  have hs : 0 ≤ s := sub_nonneg.mpr hj
  have ht : 0 < t := by positivity
  have hst : t = s + (1 + α) := by simp only [s, t]; ring
  have hqs : q ^ s ≤ 1 := Real.rpow_le_one hq0.le hq1.le hs
  have hqt : q ^ t < 1 := Real.rpow_lt_one hq0.le hq1 ht
  have hden : 0 < 1 - q ^ t := sub_pos.mpr hqt
  refine ⟨div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hqs)) hden.le, ?_⟩
  rw [factor, div_le_div_iff₀ hden ht]
  have hL : Real.log q < 0 := Real.log_neg hq0 hq1
  have hw : 0 < -Real.log q / 2 := by linarith
  have key := mul_sinh_le_mul_sinh (mul_nonneg hs hw.le)
    (mul_le_mul_of_nonneg_right (by linarith : s ≤ t) hw.le)
  have hL0 : Real.log q ≠ 0 := hL.ne
  have hA : q ^ ((1 + α) / 2) * (1 - q ^ s) =
      2 * Real.exp (Real.log q * t / 2) * Real.sinh (s * (-Real.log q / 2)) := by
    rw [Real.sinh_eq, Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0, hst]
    ring_nf
    simp only [← Real.exp_add]
    ring_nf
  have hB : 1 - q ^ t =
      2 * Real.exp (Real.log q * t / 2) * Real.sinh (t * (-Real.log q / 2)) := by
    rw [Real.sinh_eq, Real.rpow_def_of_pos hq0]
    ring_nf
    simp only [← Real.exp_add]
    rw [sq, ← Real.exp_add]
    ring_nf
    rw [Real.exp_zero]
    ring
  have hmu : q ^ μ ≤ q ^ ((1 + α) / 2) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hμ
  calc q ^ μ * (1 - q ^ s) * t ≤ q ^ ((1 + α) / 2) * (1 - q ^ s) * t := by
        gcongr
    _ = 2 * Real.exp (Real.log q * t / 2) / (-Real.log q / 2) *
          (t * (-Real.log q / 2) * Real.sinh (s * (-Real.log q / 2))) := by
        rw [hA]; field_simp
    _ ≤ 2 * Real.exp (Real.log q * t / 2) / (-Real.log q / 2) *
          (s * (-Real.log q / 2) * Real.sinh (t * (-Real.log q / 2))) := by
        gcongr
    _ = s * (1 - q ^ t) := by rw [hB]; field_simp

/-- The real coefficients `∏_{j<n} (j - α)/(j + 1) = (-1)ⁿ binom(α, n)`. -/
@[expose]
noncomputable def binomCoeff (α : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, ((j : ℝ) - α) / ((j : ℝ) + 1)

/-- The defining product of `binomCoeff`. -/
theorem binomCoeff_def (α : ℝ) (n : ℕ) :
    binomCoeff α n = ∏ j ∈ range n, ((j : ℝ) - α) / ((j : ℝ) + 1) := rfl

/-- The binomial series `(1 - z)^α = ∑ binomCoeff α n zⁿ` in the open unit disk. -/
theorem hasSum_binomCoeff (α : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => (binomCoeff α n : ℂ) * z ^ n) ((1 - z) ^ (α : ℂ)) := by
  have hy : -z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_neg, ← ofReal_norm,
      ENNReal.ofReal_lt_one]
    exact hz
  have hchoose (n : ℕ) : Ring.choose (α : ℂ) n = (-1) ^ n * (binomCoeff α n : ℂ) := by
    rw [Ring.choose_eq_smul, ← Polynomial.aeval_eq_smeval, binomCoeff, Complex.ofReal_prod]
    rw [show (Polynomial.aeval (α : ℂ)) (descPochhammer ℤ n) =
        (descPochhammer ℂ n).eval (α : ℂ) by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, descPochhammer_map]]
    rw [descPochhammer_eval_eq_prod_range, smul_eq_mul]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, prod_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ]
      have hn : ((n : ℂ) + 1) ≠ 0 := by norm_cast
      calc ((n + 1 : ℕ) : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ * ((∏ j ∈ range n, ((α : ℂ) - j)) *
            ((α : ℂ) - n)) =
          ((n.factorial : ℂ)⁻¹ * ∏ j ∈ range n, ((α : ℂ) - j)) * (((α : ℂ) - n) / (n + 1)) := by
            push_cast; ring
        _ = _ := by rw [ih]; push_cast; field_simp; ring
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))).hasSum hy
  rw [zero_add, ← sub_eq_add_neg] at h
  convert h using 2 with n
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, hchoose,
    smul_eq_mul, neg_pow]
  have h1 : ((-1 : ℂ) ^ n) * ((-1) ^ n) = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-((binomCoeff α n : ℂ) * z ^ n)) * h1

/-- The real binomial series `(1 - r)^α = ∑ binomCoeff α n rⁿ` on `[0, 1)`. -/
theorem hasSum_binomCoeff_real (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n => binomCoeff α n * r ^ n) ((1 - r) ^ α) := by
  have h := hasSum_binomCoeff α (z := r)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow (by linarith)] at h
  exact_mod_cast h

/-- Past `⌈α⌉₊` the coefficients keep one sign: `binomCoeff α (m + k) = binomCoeff α m * T` with
`T ≥ 0`. -/
theorem abs_binomCoeff_add {α : ℝ} (k : ℕ) :
    |binomCoeff α (⌈α⌉₊ + k)| = (if 0 ≤ binomCoeff α ⌈α⌉₊ then 1 else -1) *
      binomCoeff α (⌈α⌉₊ + k) := by
  set m := ⌈α⌉₊
  have hT : 0 ≤ ∏ j ∈ Ico m (m + k), ((j : ℝ) - α) / ((j : ℝ) + 1) := by
    refine prod_nonneg fun j hj => div_nonneg ?_ (by positivity)
    have := (mem_Ico.mp hj).1
    have hm : α ≤ (m : ℝ) := Nat.le_ceil α
    have : (m : ℝ) ≤ j := by exact_mod_cast this
    linarith
  rw [binomCoeff, ← prod_range_mul_prod_Ico _ (Nat.le_add_right m k), ← binomCoeff, abs_mul,
    abs_of_nonneg hT]
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.mp h)]; ring

/-- For `α ≥ 0` the binomial coefficients `binomCoeff α n` are absolutely summable: past `⌈α⌉₊`
they keep one sign, and their weighted partial sums are bounded through `(1 - r)^α ≤ 1`. -/
theorem summable_abs_binomCoeff {α : ℝ} (hα : 0 ≤ α) : Summable fun n => |binomCoeff α n| := by
  set m := ⌈α⌉₊
  set σ : ℝ := if 0 ≤ binomCoeff α m then 1 else -1
  have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
  set C : ℝ := 1 + ∑ n ∈ range m, |binomCoeff α n|
  -- partial sums of the shifted absolute series, weighted by `r^n`, are bounded by `C`
  have hbound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
      ∑ k ∈ range K, |binomCoeff α (k + m)| * r ^ (k + m) ≤ C := by
    have hs := (hasSum_nat_add_iff' m).mpr (hasSum_binomCoeff_real α hr0 hr1)
    have hs' := hs.mul_left σ
    have hterm (k : ℕ) : σ * (binomCoeff α (k + m) * r ^ (k + m)) =
        |binomCoeff α (k + m)| * r ^ (k + m) := by
      rw [add_comm k m, abs_binomCoeff_add k]; ring
    simp only [hterm] at hs'
    refine (sum_le_hasSum (range K) (fun k _ => by positivity) hs').trans ?_
    calc σ * ((1 - r) ^ α - ∑ i ∈ range m, binomCoeff α i * r ^ i)
        ≤ |σ * ((1 - r) ^ α - ∑ i ∈ range m, binomCoeff α i * r ^ i)| := le_abs_self _
      _ ≤ |(1 - r) ^ α| + ∑ i ∈ range m, |binomCoeff α i * r ^ i| := by
          rw [abs_mul, hσ, one_mul]
          exact (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
      _ ≤ C := by
          refine add_le_add ?_ (sum_le_sum fun i _ => ?_)
          · rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
            linarith [Real.rpow_le_one (by linarith : 0 ≤ 1 - r) (by linarith : 1 - r ≤ 1) hα]
          · rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 i)]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr0 hr1.le)
  have hK (K : ℕ) : ∑ k ∈ range K, |binomCoeff α (k + m)| ≤ C := by
    have hlim : Tendsto (fun r : ℝ => ∑ k ∈ range K, |binomCoeff α (k + m)| * r ^ (k + m))
        (𝓝[<] 1) (𝓝 (∑ k ∈ range K, |binomCoeff α (k + m)| * 1 ^ (k + m))) :=
      ((by fun_prop : Continuous fun r : ℝ =>
        ∑ k ∈ range K, |binomCoeff α (k + m)| * r ^ (k + m)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    simp only [one_pow, mul_one] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact hbound r hr.1.le hr.2 K
  exact (summable_nat_add_iff m).mp
    (summable_of_sum_range_le (fun k => abs_nonneg _) hK)

/-- `z ↦ (1 - z)^α` is continuous on the closed unit disk for `α ≥ 0`. -/
theorem continuousOn_one_sub_cpow {α : ℝ} (hα : 0 ≤ α) :
    ContinuousOn (fun z : ℂ => (1 - z) ^ (α : ℂ)) (Metric.closedBall 0 1) := by
  rcases hα.eq_or_lt with rfl | hα
  · simp only [Complex.ofReal_zero, Complex.cpow_zero]; exact continuousOn_const
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h1 : z = 1
  · subst h1
    have h := Complex.continuousAt_cpow_zero_of_re_pos (z := (α : ℂ)) (by simpa using hα)
    have hc : ContinuousAt (fun w : ℂ => ((1 - w), (α : ℂ))) 1 := by fun_prop
    exact h.comp_of_eq hc (by simp)
  · have hslit : 1 - z ∈ Complex.slitPlane := by
      left
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
      rcases hre.lt_or_eq with hre | hre
      · simp only [Complex.sub_re, Complex.one_re]; linarith
      · exfalso
        apply h1
        have him : z.im = 0 := by
          have := Complex.sq_norm z
          rw [Complex.normSq_apply] at this
          nlinarith [Complex.norm_nonneg z, sq_nonneg z.im]
        exact Complex.ext hre him
    exact (continuousAt_const.sub continuousAt_id).cpow continuousAt_const hslit

/-- The binomial series converges to `(1 - z)^α` on the closed unit disk for `α ≥ 0`. -/
theorem hasSum_binomCoeff_closedBall {α : ℝ} (hα : 0 ≤ α) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    HasSum (fun n => (binomCoeff α n : ℂ) * z ^ n) ((1 - z) ^ (α : ℂ)) := by
  have hb := summable_abs_binomCoeff hα
  have hle (n : ℕ) (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
      ‖(binomCoeff α n : ℂ) * w ^ n‖ ≤ |binomCoeff α n| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
  have hsum : Summable fun n => (binomCoeff α n : ℂ) * z ^ n :=
    Summable.of_norm_bounded hb fun n => hle n z hz
  have heq : Set.EqOn (fun w : ℂ => ∑' n, (binomCoeff α n : ℂ) * w ^ n)
      (fun w : ℂ => (1 - w) ^ (α : ℂ)) (Metric.closedBall 0 1) := by
    refine Set.EqOn.of_subset_closure (s := Metric.ball 0 1) ?_ ?_
      (continuousOn_one_sub_cpow hα) Metric.ball_subset_closedBall ?_
    · intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact (hasSum_binomCoeff α hw).tsum_eq
    · exact continuousOn_tsum (fun n => by fun_prop) hb hle
    · rw [closure_ball _ one_ne_zero]
  have h := heq hz
  simp only at h
  rw [← h]
  exact hsum.hasSum

/-- Eventually as `q → 1⁻`, the coefficients `∏_{j<n} factor` are dominated by a constant
multiple of `|binomCoeff α n|`, for `α ≥ 0` and `μ ≥ (1 + α)/2`. -/
theorem exists_eventually_abs_prod_factor_le {α μ : ℝ} (hα : 0 ≤ α) (hμ : (1 + α) / 2 ≤ μ) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝[<] 1, ∀ n : ℕ,
      |∏ j ∈ range n, factor α μ q j| ≤ C * |binomCoeff α n| := by
  set m := ⌈α⌉₊
  set bf : ℕ → ℝ := fun j => ((j : ℝ) - α) / ((j : ℝ) + 1)
  have hbf (j : ℕ) (hj : j < m) : 0 < |bf j| := by
    refine abs_pos.mpr (div_ne_zero ?_ (by positivity))
    have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    have := Nat.ceil_lt_add_one hα
    linarith
  set w : ℕ → ℝ := fun j => if j < m then (|bf j| + 1) / |bf j| else 1
  have hw1 (j : ℕ) : 1 ≤ w j := by
    simp only [w]; split_ifs with h
    · rw [le_div_iff₀ (hbf j h)]; linarith
    · exact le_rfl
  refine ⟨∏ j ∈ range m, w j, ?_⟩
  have hsmall : ∀ᶠ q in 𝓝[<] 1, ∀ j ∈ range m, |factor α μ q j| < |bf j| + 1 := by
    refine (Filter.eventually_all_finset _).mpr fun j _ => ?_
    have h := (tendsto_factor α μ j).abs
    exact h.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hsmall, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq hq01 n
  have hfac (j : ℕ) : |factor α μ q j| ≤ w j * |bf j| := by
    by_cases hj : j < m
    · simp only [w, hj, ↓reduceIte]
      rw [div_mul_cancel₀ _ (hbf j hj).ne']
      exact (hq j (mem_range.mpr hj)).le
    · simp only [w, hj, ↓reduceIte, one_mul]
      have hjα : α ≤ j := (Nat.le_ceil α).trans (by exact_mod_cast not_lt.mp hj)
      obtain ⟨h0, h1⟩ := factor_mem_Icc hα hjα hμ hq01.1 hq01.2
      rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
      exact h1
  calc |∏ j ∈ range n, factor α μ q j| = ∏ j ∈ range n, |factor α μ q j| := abs_prod _ _
    _ ≤ ∏ j ∈ range n, (w j * |bf j|) :=
        prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hfac j
    _ = (∏ j ∈ range n, w j) * |binomCoeff α n| := by
        rw [prod_mul_distrib, binomCoeff, abs_prod]
    _ ≤ (∏ j ∈ range m, w j) * |binomCoeff α n| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc ∏ j ∈ range n, w j ≤ ∏ j ∈ range (m + n), w j :=
              prod_le_prod_of_subset_of_one_le₀ (range_subset_range.mpr (by omega))
                (fun j _ => zero_le_one.trans (hw1 j)) fun j _ _ => hw1 j
          _ = (∏ j ∈ range m, w j) * ∏ j ∈ Ico m (m + n), w j :=
              (prod_range_mul_prod_Ico w (Nat.le_add_right m n)).symm
          _ = ∏ j ∈ range m, w j := by
              rw [prod_eq_one (s := Ico m (m + n)) fun j hj => by
                simp only [w, not_lt.mpr (mem_Ico.mp hj).1, ↓reduceIte], mul_one]

/-- Quotients of uniformly convergent functions converge uniformly when the limit of the
numerators is bounded and that of the denominators is bounded away from zero. -/
theorem tendstoUniformlyOn_div {ι : Type*} {l : Filter ι} {S : Set ℂ} {F G : ι → ℂ → ℂ}
    {f g : ℂ → ℂ} {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hF : TendstoUniformlyOn F f l S)
    (hG : TendstoUniformlyOn G g l S) (hf : ∀ z ∈ S, ‖f z‖ ≤ M) (hg : ∀ z ∈ S, c ≤ ‖g z‖) :
    TendstoUniformlyOn (fun i z => F i z / G i z) (fun z => f z / g z) l S := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  set K : ℝ := 2 * M / c ^ 2 + 2 / c + 1
  have hK : 0 < K := by positivity
  set η : ℝ := min (c / 2) (ε / K)
  have hη : 0 < η := by positivity
  filter_upwards [hF η hη, hG η hη] with i hFi hGi z hz
  have hgz := hg z hz
  have hg0 : 0 < ‖g z‖ := hc.trans_le hgz
  have hGz : c / 2 ≤ ‖G i z‖ := by
    have h1 := hGi z hz
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (g z) (g z - G i z)
    rw [sub_sub_cancel] at h2
    linarith [min_le_left (c / 2) (ε / K)]
  have hG0 : 0 < ‖G i z‖ := by linarith
  have hfz := hf z hz
  have hd1 := hFi z hz
  have hd2 := hGi z hz
  rw [dist_eq_norm] at hd1 hd2 ⊢
  have hkey : f z / g z - F i z / G i z =
      (f z * (G i z - g z) + g z * (f z - F i z)) / (g z * G i z) := by
    field_simp [norm_pos_iff.mp hg0, norm_pos_iff.mp hG0]
    ring
  rw [hkey, norm_div, norm_mul, div_lt_iff₀ (by positivity)]
  calc ‖f z * (G i z - g z) + g z * (f z - F i z)‖
      ≤ M * η + ‖g z‖ * η := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, ← norm_neg (G i z - g z), neg_sub]
          exact mul_le_mul hfz hd2.le (norm_nonneg _) hM
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hd1.le (norm_nonneg _)
    _ < ε * (‖g z‖ * ‖G i z‖) := by
        have hηK : η * K ≤ ε := by
          have := min_le_right (c / 2) (ε / K)
          rwa [le_div_iff₀ hK] at this
        set P := ‖g z‖ * ‖G i z‖
        have hP : c ^ 2 / 2 ≤ P := by
          have := mul_le_mul hgz hGz (by positivity) hg0.le
          nlinarith
        have a1 : M * η ≤ 2 * M / c ^ 2 * η * P := by
          have h : 1 ≤ 2 * P / c ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
          calc M * η = M * η * 1 := by ring
            _ ≤ M * η * (2 * P / c ^ 2) := by gcongr
            _ = 2 * M / c ^ 2 * η * P := by ring
        have a2 : ‖g z‖ * η ≤ 2 / c * η * P := by
          have h : 1 ≤ 2 * ‖G i z‖ / c := by rw [le_div_iff₀ hc]; linarith
          calc ‖g z‖ * η = ‖g z‖ * η * 1 := by ring
            _ ≤ ‖g z‖ * η * (2 * ‖G i z‖ / c) := by gcongr
            _ = 2 / c * η * P := by simp only [P]; ring
        have a3 : η * P * K ≤ ε * P := by nlinarith
        have a4 : 2 * M / c ^ 2 * η * P + 2 / c * η * P < η * P * K := by
          simp only [K]; nlinarith
        linarith

end ProductRatio

open ProductRatio in
/-- Uniform q-binomial product-ratio convergence on the closed unit disk.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.2.4. -/
theorem tendstoUniformlyOn_qPochhammerInf_ratio {lam mu : ℝ}
    (horder : lam ≤ mu) (hsum : 1 ≤ mu + lam) :
    TendstoUniformlyOn (fun q : ℝ => fun z : ℂ =>
      qPochhammerInf (((q ^ lam : ℝ) : ℂ) * z) q /
        qPochhammerInf (((q ^ mu : ℝ) : ℂ) * z) q)
      (fun z : ℂ => (1 - z) ^ ((mu - lam : ℝ) : ℂ)) (𝓝[<] 1)
      (Metric.closedBall 0 1) := by
  have hα : 0 ≤ mu - lam := sub_nonneg.mpr horder
  have hμ : (1 + (mu - lam)) / 2 ≤ mu := by linarith
  have hmu0 : 0 < mu := by linarith
  obtain ⟨C, hC⟩ := exists_eventually_abs_prod_factor_le hα hμ
  have hb := summable_abs_binomCoeff hα
  have hlim (n : ℕ) : Tendsto (fun q => |∏ j ∈ Finset.range n, factor (mu - lam) mu q j -
      binomCoeff (mu - lam) n|) (𝓝[<] 1) (𝓝 0) := by
    have h := tendsto_finsetProd (Finset.range n) fun j _ => tendsto_factor (mu - lam) mu j
    have h' := (h.sub_const (binomCoeff (mu - lam) n)).abs
    rwa [binomCoeff, sub_self, abs_zero] at h'
  have hbound : ∀ᶠ q in 𝓝[<] 1, ∀ n, ‖|∏ j ∈ Finset.range n, factor (mu - lam) mu q j -
      binomCoeff (mu - lam) n|‖ ≤ C * |binomCoeff (mu - lam) n| + |binomCoeff (mu - lam) n| := by
    filter_upwards [hC] with q hq n
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hq n) le_rfl)
  have htann := tendsto_tsum_of_dominated_convergence ((hb.mul_left C).add hb) hlim hbound
  simp only [tsum_zero] at htann
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [htann.eventually (gt_mem_nhds hε), hbound,
    Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq hqb hq01 z hz
  have hz' : ‖z‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
  have hR := hasSum_ratio (lam := lam) hmu0 hq01.1 hq01.2 hz'
  have hB := hasSum_binomCoeff_closedBall hα hz
  have hsumm : Summable fun n => |∏ j ∈ Finset.range n, factor (mu - lam) mu q j -
      binomCoeff (mu - lam) n| :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _)
      (fun n => by simpa only [Real.norm_eq_abs, abs_abs] using hqb n) ((hb.mul_left C).add hb)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((hB.sub hR).norm_le_of_bounded hsumm.hasSum fun n => ?_) hq
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm, norm_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz')

/-- For arbitrary real exponents the product-ratio limit is locally uniform away from one.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.2.4. -/
theorem tendstoLocallyUniformlyOn_qPochhammerInf_ratio (lam mu : ℝ) :
    TendstoLocallyUniformlyOn (fun q : ℝ => fun z : ℂ =>
      qPochhammerInf (((q ^ lam : ℝ) : ℂ) * z) q /
        qPochhammerInf (((q ^ mu : ℝ) : ℂ) * z) q)
      (fun z : ℂ => (1 - z) ^ ((mu - lam : ℝ) : ℂ)) (𝓝[<] 1)
      {z | ‖z‖ ≤ 1 ∧ z ≠ 1} := by
  set ν : ℝ := |lam| + |mu| + 1
  have hA := tendstoUniformlyOn_qPochhammerInf_ratio (lam := lam) (mu := ν)
    (by simp only [ν]; linarith [le_abs_self lam, abs_nonneg mu])
    (by simp only [ν]; linarith [neg_abs_le lam, abs_nonneg mu])
  have hB := tendstoUniformlyOn_qPochhammerInf_ratio (lam := mu) (mu := ν)
    (by simp only [ν]; linarith [le_abs_self mu, abs_nonneg lam])
    (by simp only [ν]; linarith [neg_abs_le mu, abs_nonneg lam])
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hx1 : 0 < ‖1 - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx.2))
  set δ := ‖1 - x‖ / 2
  have hδ : 0 < δ := by positivity
  set T : Set ℂ := Metric.closedBall 0 1 ∩ {z | δ ≤ ‖1 - z‖}
  have hT : T ∈ 𝓝[{z | ‖z‖ ≤ 1 ∧ z ≠ 1}] x := by
    refine mem_nhdsWithin.mpr ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
      fun z ⟨hzb, hzS⟩ => ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hzS.1, ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzb
    have h := norm_sub_norm_le (1 - x) (z - x)
    rw [show 1 - x - (z - x) = 1 - z by ring] at h
    show δ ≤ ‖1 - z‖
    linarith [show δ = ‖1 - x‖ / 2 from rfl]
  have hdiv := ProductRatio.tendstoUniformlyOn_div (S := T) (c := δ ^ (ν - mu)) (M := 2 ^ (ν - lam))
    (by positivity) (by positivity) (hA.mono Set.inter_subset_left)
    (hB.mono Set.inter_subset_left) (fun z hz => ?_) (fun z hz => ?_)
  rotate_left
  · rw [Complex.norm_cpow_real]
    have h2 : ‖1 - z‖ ≤ 2 := by
      have := hz.1
      rw [Metric.mem_closedBall, dist_zero_right] at this
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    exact Real.rpow_le_rpow (norm_nonneg _) h2
      (by simp only [ν]; linarith [le_abs_self lam, abs_nonneg mu])
  · rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow hδ.le hz.2
      (by simp only [ν]; linarith [le_abs_self mu, abs_nonneg lam])
  rw [Metric.tendstoUniformlyOn_iff] at hdiv
  refine ⟨T, hT, ?_⟩
  filter_upwards [hdiv ε hε, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq hq01 z hz
  have hz1 : 1 - z ≠ 0 := by
    intro h
    have h2 : δ ≤ ‖1 - z‖ := hz.2
    rw [h, norm_zero] at h2
    linarith
  have hzn : ‖z‖ ≤ 1 := by have := hz.1; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hqn : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq01.1.le]; exact hq01.2
  have hden : qPochhammerInf (((q ^ ν : ℝ) : ℂ) * z) q ≠ 0 := by
    refine qPochhammerInf_ne_zero_of_norm_lt_one ?_ hqn
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq01.1.le _)]
    calc q ^ ν * ‖z‖ ≤ q ^ ν * 1 :=
          mul_le_mul_of_nonneg_left hzn (Real.rpow_nonneg hq01.1.le _)
      _ < 1 := by
        rw [mul_one]
        exact Real.rpow_lt_one hq01.1.le hq01.2 (by simp only [ν]; positivity)
  have hlim : (1 - z) ^ (((ν - lam : ℝ)) : ℂ) / (1 - z) ^ (((ν - mu : ℝ)) : ℂ) =
      (1 - z) ^ (((mu - lam : ℝ)) : ℂ) := by
    rw [← Complex.cpow_sub _ _ hz1]; congr 1; push_cast; ring
  have hfun : qPochhammerInf (((q ^ lam : ℝ) : ℂ) * z) q /
        qPochhammerInf (((q ^ ν : ℝ) : ℂ) * z) q /
      (qPochhammerInf (((q ^ mu : ℝ) : ℂ) * z) q / qPochhammerInf (((q ^ ν : ℝ) : ℂ) * z) q) =
      qPochhammerInf (((q ^ lam : ℝ) : ℂ) * z) q / qPochhammerInf (((q ^ mu : ℝ) : ℂ) * z) q := by
    rw [div_div_div_cancel_right₀ hden]
  have := hq z hz
  rwa [hlim, hfun] at this

end DLMF.QSeries
