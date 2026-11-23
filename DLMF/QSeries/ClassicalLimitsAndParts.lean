/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import DLMF.QSeries.QCalculus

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
Andrews–Askey–Roy, *Special Functions*, §10.1
(synopsis AAR-10.1–10.2.4). -/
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

/-- Jackson integrals of continuous functions tend to ordinary integrals as q tends to one.
Andrews–Askey–Roy, *Special Functions*, §10.1
(synopsis AAR-10.1–10.2.4). -/
theorem tendsto_jacksonIntegral_one {a : ℝ} (ha : 0 ≤ a) (f : ℂ → ℂ)
    (hf : ContinuousOn (fun x : ℝ => f x) (Set.Icc 0 a)) :
    Tendsto (fun q : ℝ => jacksonIntegral q a f) (𝓝[<] 1)
      (𝓝 (∫ x : ℝ in (0 : ℝ)..a, f x)) := by
  sorry

/-- Uniform q-binomial product-ratio convergence on the closed unit disk.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.2.4
(synopsis AAR-10.1–10.2.4). -/
theorem tendstoUniformlyOn_qPochhammerInf_ratio {lam mu : ℝ}
    (horder : lam ≤ mu) (hsum : 1 ≤ mu + lam) :
    TendstoUniformlyOn (fun q : ℝ => fun z : ℂ =>
      qPochhammerInf (((q ^ lam : ℝ) : ℂ) * z) q /
        qPochhammerInf (((q ^ mu : ℝ) : ℂ) * z) q)
      (fun z : ℂ => (1 - z) ^ ((mu - lam : ℝ) : ℂ)) (𝓝[<] 1)
      (Metric.closedBall 0 1) := by
  sorry

/-- For arbitrary real exponents the product-ratio limit is locally uniform away from one.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.2.4
(synopsis AAR-10.1–10.2.4). -/
theorem tendstoLocallyUniformlyOn_qPochhammerInf_ratio (lam mu : ℝ) :
    TendstoLocallyUniformlyOn (fun q : ℝ => fun z : ℂ =>
      qPochhammerInf (((q ^ lam : ℝ) : ℂ) * z) q /
        qPochhammerInf (((q ^ mu : ℝ) : ℂ) * z) q)
      (fun z : ℂ => (1 - z) ^ ((mu - lam : ℝ) : ℂ)) (𝓝[<] 1)
      {z | ‖z‖ ≤ 1 ∧ z ≠ 1} := by
  sorry

end DLMF.QSeries
