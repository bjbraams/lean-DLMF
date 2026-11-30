/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.QGamma
public import DLMF.QHypergeometric.Calculus.JacksonIntegral
public import DLMF.QHypergeometric.Basic.Series
import DLMF.QSeries.Basic.ProductAnalyticity
import Mathlib.Analysis.Normed.Group.Tannery
import DLMF.QSeries.Heine
import DLMF.QSeries.Pochhammer
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# `q`-beta integrals (DLMF §17.13)

This file evaluates the two-ended Jackson `q`-beta integral of DLMF 17.13.1–17.13.2. The
ordinary Mellin `q`-beta integral and the bilateral Jackson integral (DLMF 17.13.3–17.13.4)
are in `DLMF.QHypergeometric.Integrals.Mellin`.

## Main definitions

* `jacksonBetaKernel`: the two-ended Jackson `q`-beta kernel.

## Main results

* `jacksonBeta_integral`, `jacksonBeta_integral_qGamma`: the two-ended `q`-beta integral and
  its `q`-Gamma normalization (DLMF 17.13.1–17.13.2).

## Implementation notes

Finite Jackson integrals reuse `QSeries.jacksonIntegral` through the adapters
in `DLMF.QHypergeometric.Calculus`. Every evaluated integral asserts convergence of its
defining series. For the two-ended integral, a telescoping first-moment formula gives a
shift recurrence after multiplication by the denominator products. Geometric convergence
then reduces the integral to the zero-parameter case.
-/

public noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
open DLMF.QSeries
namespace DLMF.QHypergeometric

/-- The two-ended Jackson q-beta kernel. -/
@[expose]
def jacksonBetaKernel (a b c d q x : ℂ) : ℂ :=
  qPochhammerInf (-q*x/c) q * qPochhammerInf (q*x/d) q /
    (qPochhammerInf (-a*x/c) q * qPochhammerInf (b*x/d) q)

/-- The defining formula of `jacksonBetaKernel`. -/
theorem jacksonBetaKernel_def (a b c d q x : ℂ) :
    jacksonBetaKernel a b c d q x = qPochhammerInf (-q*x/c) q * qPochhammerInf (q*x/d) q /
        (qPochhammerInf (-a*x/c) q * qPochhammerInf (b*x/d) q) := rfl

namespace JacksonBeta

/-- The Jackson beta kernel with endpoints `y` and `1`, obtained by scaling by `d`. -/
private def kernel (q y a b x : ℂ) : ℂ :=
  qPochhammerInf (q * x / y) q * qPochhammerInf (q * x) q /
    (qPochhammerInf (a * x / y) q * qPochhammerInf (b * x) q)

/-- The endpoint sum with the common Jackson factor `1-q` omitted. -/
private def endpoint (q x : ℂ) (f : ℂ → ℂ) : ℂ :=
  ∑' n : ℕ, f (x * q ^ n) * q ^ n

/-- The two-endpoint sum with the common Jackson factor `1-q` omitted. -/
private def integral (q y : ℂ) (f : ℂ → ℂ) : ℂ :=
  endpoint q 1 f - y * endpoint q y f

/-- The endpoint sum is linear on kernels with summable endpoint series. -/
private theorem integral_linear {q y : ℂ} {f g : ℂ → ℂ} (u v : ℂ)
    (hf : ∀ x ∈ ({1, y} : Set ℂ), Summable (fun n : ℕ => f (x * q ^ n) * q ^ n))
    (hg : ∀ x ∈ ({1, y} : Set ℂ), Summable (fun n : ℕ => g (x * q ^ n) * q ^ n)) :
    integral q y (fun x => u * f x + v * g x) =
      u * integral q y f + v * integral q y g := by
  have h (x : ℂ) (hx : x ∈ ({1, y} : Set ℂ)) :
      endpoint q x (fun x => u * f x + v * g x) =
        u * endpoint q x f + v * endpoint q x g := by
    simp only [endpoint, add_mul, mul_assoc]
    rw [((hf x hx).mul_left u).tsum_add ((hg x hx).mul_left v), tsum_mul_left, tsum_mul_left]
  simp only [integral, h 1 (by simp), h y (by simp)]
  ring

/-- A regular normalized denominator remains nonzero after moving along either grid. -/
private theorem denominator_ne_zero {q a b y : ℂ} (hq : ‖q‖ < 1)
    (hden : QDenominatorRegular [a, b, b * y, a / y] q)
    (x : ℂ) (hx : x ∈ ({1, y} : Set ℂ)) (n : ℕ) :
    qPochhammerInf (a * (x * q ^ n) / y) q ≠ 0 ∧
      qPochhammerInf (b * (x * q ^ n)) q ≠ 0 := by
  have h (w : ℂ) (hw : w ∈ [a, b, b * y, a / y]) : qPochhammerInf (w * q ^ n) q ≠ 0 :=
    qPochhammerInf_ne_zero hq fun j => sub_ne_zero.mpr <| Ne.symm <| by
      simpa only [pow_add, mul_assoc] using hden w hw (n + j)
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · rw [one_mul, mul_div_right_comm]
    exact ⟨h (a / y) (by simp), h b (by simp)⟩
  · have hx' : x = y := Set.mem_singleton_iff.mp hx
    subst x
    by_cases hy : y = 0
    · simp [hy]
    rw [show a * (y * q ^ n) / y = a * q ^ n by field_simp, ← mul_assoc]
    exact ⟨h a (by simp), h (b * y) (by simp)⟩

/-- The grid sums converge for the beta kernel and its first moment. -/
private theorem summable_endpoint_moments {q y a b : ℂ} (hq : ‖q‖ < 1)
    (x : ℂ) (k : ℕ) :
    Summable (fun n : ℕ => ((x * q ^ n) ^ k * kernel q y a b (x * q ^ n)) * q ^ n) := by
  have hc := (differentiable_qPochhammerInf_left hq).continuous
  have hp (f : ℂ → ℂ) (hf : ContinuousAt f 0) :
      ContinuousAt (fun x => qPochhammerInf (f x) q) 0 :=
    hc.continuousAt.comp hf
  have hK : ContinuousAt (kernel q y a b) 0 := by
    unfold kernel
    refine ((hp _ (by fun_prop)).mul (hp _ (by fun_prop))).div
      ((hp _ (by fun_prop)).mul (hp _ (by fun_prop))) ?_
    simp
  have hlim : Tendsto (fun n : ℕ => x * q ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul x
  have hlim' := ((continuousAt_id.pow k).mul hK).norm.tendsto.comp hlim
  obtain ⟨B, hB⟩ := hlim'.bddAbove_range
  exact ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left B).of_norm_bounded fun n => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hB ⟨n, rfl⟩) (by positivity)

/-- The moment relation is the telescoping sum of the kernel's shifted endpoint factor. -/
private theorem integral_first_moment {q a b y : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0)
    (hden : QDenominatorRegular [a, b, b * y, a / y] q) :
    (1 - a * b) * integral q y (fun t => t * kernel q y a b t) =
      (1 + y - a - b * y) * integral q y (kernel q y a b) := by
  let K := kernel q y a b
  let F (t : ℂ) := (1 - t / y) * (1 - t) * K t
  let f (t : ℂ) := (a - 1 + (b - 1) * y) * K t + (1 - a * b) * (t * K t)
  have hK (x : ℂ) :
      Summable (fun n : ℕ => K (x * q ^ n) * q ^ n) := by
    simpa only [pow_zero, one_mul, K] using
      summable_endpoint_moments (a := a) (b := b) (y := y) hq x 0
  have hM (x : ℂ) :
      Summable (fun n : ℕ => ((x * q ^ n) * K (x * q ^ n)) * q ^ n) := by
    simpa only [pow_one, K] using summable_endpoint_moments (a := a) (b := b) (y := y) hq x 1
  have hdiff (x : ℂ) (hx : x ∈ ({1, y} : Set ℂ)) (n : ℕ) :
      F (x * q ^ n) - F (x * q ^ (n + 1)) = (x * q ^ n) / y * f (x * q ^ n) := by
    let t := x * q ^ n
    have hnext : x * q ^ (n + 1) = q * t := by simp only [t, pow_succ]; ring
    have ha : qPochhammerInf (a * t / y) q ≠ 0 := (denominator_ne_zero hq hden x hx n).1
    have hb : qPochhammerInf (b * t) q ≠ 0 := (denominator_ne_zero hq hden x hx n).2
    have hA := qPochhammerInf_shift hq (a := a * t / y)
    have hB := qPochhammerInf_shift hq (a := b * t)
    have hF : F (q * t) = (1 - a * t / y) * (1 - b * t) * K t := by
      dsimp only [F, K, kernel]
      rw [show q * (q * t) / y = (q * t / y) * q by ring,
        show q * (q * t) = q * t * q by ring,
        show a * (q * t) / y = (a * t / y) * q by ring,
        show b * (q * t) = b * t * q by ring,
        qPochhammerInf_shift hq (a := q * t / y), qPochhammerInf_shift hq (a := q * t),
        hA, hB]
      have hA' : qPochhammerInf (a * t / y * q) q ≠ 0 := fun he => ha (by simp [hA, he])
      have hB' : qPochhammerInf (b * t * q) q ≠ 0 := fun he => hb (by simp [hB, he])
      have hA0 : 1 - a * t / y ≠ 0 := fun he => ha (by simp [hA, he])
      have hB0 : 1 - b * t ≠ 0 := fun he => hb (by simp [hB, he])
      generalize (1 - a * t / y) = A at hA0 ⊢
      generalize (1 - b * t) = B at hB0 ⊢
      generalize qPochhammerInf (a * t / y * q) q = C at hA' ⊢
      generalize qPochhammerInf (b * t * q) q = D at hB' ⊢
      field_simp
    rw [hnext, hF]
    dsimp only [F, f]
    generalize K t = kt
    field_simp
    ring
  have hlimit (x : ℂ) : Tendsto (fun n : ℕ => F (x * q ^ n)) atTop (𝓝 1) := by
    have hc := (differentiable_qPochhammerInf_left hq).continuous
    have hf : ContinuousAt F 0 := by
      dsimp only [F, K, kernel]
      fun_prop (disch := simp)
    simpa only [Function.comp_def, F, K, kernel, mul_zero, zero_div, sub_zero,
      qPochhammerInf_zero_param, one_mul, div_one] using hf.tendsto.comp
        (show Tendsto (fun n : ℕ => x * q ^ n) atTop (𝓝 0) by
          simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul x)
  have hboundary (x : ℂ) (hx : x ∈ ({1, y} : Set ℂ)) :
      x / y * endpoint q x f = -1 := by
    have hs : Summable (fun n : ℕ => f (x * q ^ n) * q ^ n) := by
      simpa only [f, add_mul, mul_assoc] using
        ((hK x).mul_left (a - 1 + (b - 1) * y)).add ((hM x).mul_left (1 - a * b))
    have hs' : HasSum (fun n : ℕ => F (x * q ^ n) - F (x * q ^ (n + 1)))
        (x / y * endpoint q x f) := by
      convert hs.hasSum.mul_left (x / y) using 1
      · funext n
        rw [hdiff x hx n]
        ring
      · rfl
    have hx0 : F x = 0 := by
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · simp [F]
      · simp [Set.mem_singleton_iff.mp hx, F, hy]
    refine tendsto_nhds_unique hs'.tendsto_sum_nat ?_
    simp only [Finset.sum_range_sub' (fun n : ℕ => F (x * q ^ n)), pow_zero, mul_one, hx0, zero_sub]
    exact (hlimit x).neg
  have hz : integral q y f = 0 := by
    have h1 := hboundary 1 (by simp)
    have hy' := hboundary y (by simp)
    dsimp only [integral]
    rw [div_self hy, one_mul] at hy'
    calc endpoint q 1 f - y * endpoint q y f = y * (1 / y * endpoint q 1 f - endpoint q y f) := by
          field_simp
      _ = 0 := by rw [h1, hy', sub_self, mul_zero]
  have he := integral_linear (y := y) (q := q) (a - 1 + (b - 1) * y) (1 - a * b)
    (f := K) (g := fun x => x * K x) (fun x _ => hK x) (fun x _ => hM x)
  change integral q y f = _ at he
  rw [hz] at he
  linear_combination -he

/-- The integral with both denominator products at both endpoints multiplied in. -/
private def clearedIntegral (q y a b : ℂ) : ℂ :=
  qPochhammerInf a q * qPochhammerInf (a / y) q *
    qPochhammerInf b q * qPochhammerInf (b * y) q * integral q y (kernel q y a b)

/-- Shifting the first parameter multiplies the cleared integral by the missing factor. -/
private theorem clearedIntegral_shift {q a b y : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0)
    (hden : QDenominatorRegular [a, b, b * y, a / y] q) :
    clearedIntegral q y a b = (1 - a * b) * clearedIntegral q y (a * q) b := by
  let K := kernel q y a b
  have hshift (x : ℂ) (hx : x ∈ ({1, y} : Set ℂ)) (n : ℕ) :
      kernel q y (a * q) b (x * q ^ n) =
        1 * K (x * q ^ n) + (-(a / y)) * ((x * q ^ n) * K (x * q ^ n)) := by
    let t := x * q ^ n
    have h1 : qPochhammerInf (a * t / y) q ≠ 0 := (denominator_ne_zero hq hden x hx n).1
    have e := qPochhammerInf_shift hq (a := a * t / y)
    have h0 : 1 - a * t / y ≠ 0 := fun h => h1 (by simp [e, h])
    calc
      kernel q y (a * q) b t = (1 - a * t / y) * K t := by
        simp only [K, kernel, show a * q * t / y = a * t / y * q by ring]
        rw [e, mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ h0]
      _ = 1 * K t + (-(a / y)) * (t * K t) := by ring
  have h0 (x : ℂ) :
      Summable (fun n : ℕ => K (x * q ^ n) * q ^ n) := by
    simpa only [pow_zero, one_mul, K] using
      summable_endpoint_moments (a := a) (b := b) (y := y) hq x 0
  have h1 (x : ℂ) :
      Summable (fun n : ℕ => ((x * q ^ n) * K (x * q ^ n)) * q ^ n) := by
    simpa only [pow_one, K] using summable_endpoint_moments (a := a) (b := b) (y := y) hq x 1
  have hi : integral q y (kernel q y (a * q) b) =
      integral q y K - (a / y) * integral q y (fun x => x * K x) := by
    rw [← one_mul (integral q y K), sub_eq_add_neg, ← neg_mul,
      ← integral_linear (f := K) (g := fun x => x * K x) _ _ (fun x _ => h0 x) (fun x _ => h1 x)]
    simp only [integral, endpoint, hshift 1 (by simp), hshift y (by simp)]
  have hm := integral_first_moment hq hy hden
  have he : (1 - a) * (1 - a / y) * integral q y K =
      (1 - a * b) * integral q y (kernel q y (a * q) b) := by
    rw [hi]
    change (1 - a * b) * integral q y (fun t => t * K t) = _ at hm
    linear_combination (norm := (field_simp; ring)) (a / y) * hm
  simp only [clearedIntegral]
  rw [qPochhammerInf_shift hq (a := a), qPochhammerInf_shift hq (a := a / y),
    mul_div_right_comm a q y]
  linear_combination (qPochhammerInf (a * q) q * qPochhammerInf (a / y * q) q *
    qPochhammerInf b q * qPochhammerInf (b * y) q) * he

/-- The integral tends to its value at the limiting regular parameters. -/
private theorem tendsto_integral {q y : ℂ} {p : ℕ → ℂ × ℂ} {p₀ : ℂ × ℂ} (hq : ‖q‖ < 1)
    (hp : Tendsto p atTop (𝓝 p₀))
    (hreg : ∀ v ∈ insert p₀ (range p),
      QDenominatorRegular [v.1, v.2, v.2 * y, v.1 / y] q) :
    Tendsto (fun m => integral q y (kernel q y (p m).1 (p m).2)) atTop
      (𝓝 (integral q y (kernel q y p₀.1 p₀.2))) := by
  have hl (x : ℂ) (hx : x ∈ ({1, y} : Set ℂ)) :
      Tendsto (fun m => endpoint q x (kernel q y (p m).1 (p m).2)) atTop
        (𝓝 (endpoint q x (kernel q y p₀.1 p₀.2))) := by
    let f : (ℂ × ℂ) × ℂ → ℂ := fun v => kernel q y v.1.1 v.1.2 v.2
    let g : ℕ → ℂ := fun n => x * q ^ n
    have hg : Tendsto g atTop (𝓝 0) := by
      simpa only [g, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul x
    let s := insert p₀ (range p) ×ˢ insert 0 (range g)
    have H (v : (ℂ × ℂ) × ℂ) (hv : v ∈ s) : ContinuousAt f v := by
      have hc := (differentiable_qPochhammerInf_left hq).continuous
      have hV : v.1 ∈ insert p₀ (range p) := hv.1
      have hgV : v.2 ∈ insert 0 (range g) := hv.2
      have hden : qPochhammerInf (v.1.1 * v.2 / y) q *
          qPochhammerInf (v.1.2 * v.2) q ≠ 0 := by
        rcases Set.mem_insert_iff.mp hgV with he | ⟨n, he⟩
        · simp [he]
        · rw [← he]
          exact mul_ne_zero (denominator_ne_zero hq (hreg _ hV) x hx n).1
            (denominator_ne_zero hq (hreg _ hV) x hx n).2
      dsimp only [f, kernel]
      fun_prop (disch := exact hden)
    have hcompact : IsCompact s := hp.isCompact_insert_range.prod hg.isCompact_insert_range
    obtain ⟨B, hB⟩ :=
      hcompact.exists_bound_of_continuousOn (fun v hv => (H v hv).continuousWithinAt)
    have hpoint (n : ℕ) :
        Tendsto (fun m => kernel q y (p m).1 (p m).2 (g n) * q ^ n) atTop
          (𝓝 (kernel q y p₀.1 p₀.2 (g n) * q ^ n)) := by
      have hv : (p₀, g n) ∈ s := ⟨by simp, by simp⟩
      exact ((H _ hv).tendsto.comp (hp.prodMk_nhds tendsto_const_nhds)).mul_const _
    apply tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left B) hpoint
    exact Eventually.of_forall fun m n => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hB (p m, g n) ⟨by simp, by simp⟩) (by positivity)
  exact (hl 1 (by simp)).sub ((hl y (by simp)).const_mul y)

/-- Iterating the first parameter shift multiplies by a finite shifted factorial.
Taking the limit gives the corresponding infinite shifted factorial. -/
private theorem clearedIntegral_eq_shift_limit {q a b y : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0)
    (hden : QDenominatorRegular [a, b, b * y, a / y] q) :
    clearedIntegral q y a b = qPochhammerInf (a * b) q * clearedIntegral q y 0 b := by
  have hr (m : ℕ) : QDenominatorRegular [a * q ^ m, b, b * y, (a * q ^ m) / y] q := by
    intro w hw n
    rcases (by simpa using hw :
      w = a * q ^ m ∨ w = b ∨ w = b * y ∨ w = a * q ^ m / y) with rfl | rfl | rfl | rfl
    · simpa only [pow_add, mul_assoc] using hden a (by simp) (m + n)
    · exact hden _ (by simp) n
    · exact hden _ (by simp) n
    · simpa only [pow_add, mul_div_right_comm a, mul_assoc] using hden (a / y) (by simp) (m + n)
  have he (n : ℕ) : clearedIntegral q y a b =
      qPochhammer (a * b) q n * clearedIntegral q y (a * q ^ n) b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, clearedIntegral_shift hq hy (hr n), qPochhammer_succ]
      rw [show a * q ^ n * b = a * b * q ^ n by ring, pow_succ, mul_assoc a, mul_assoc]
      ring
  let p : ℕ → ℂ × ℂ := fun n => (a * q ^ n, b)
  have hp : Tendsto p atTop (𝓝 (0, b)) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul a
  have hreg (v : ℂ × ℂ) (hv : v ∈ insert (0, b) (range p)) :
      QDenominatorRegular [v.1, v.2, v.2 * y, v.1 / y] q := by
    rcases Set.mem_insert_iff.mp hv with rfl | ⟨m, rfl⟩
    · simp only [zero_div, QDenominatorRegular, List.mem_cons, List.not_mem_nil, or_false]
      rintro w (rfl | rfl | rfl | rfl) n
      · simp
      · exact hden _ (by simp) n
      · exact hden _ (by simp) n
      · simp
    · exact hr m
  have htc : Tendsto (fun n => clearedIntegral q y (a * q ^ n) b) atTop
      (𝓝 (clearedIntegral q y 0 b)) := by
    have hc := (differentiable_qPochhammerInf_left hq).continuous
    have hz : Tendsto (fun n => a * q ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul a
    have hzy : Tendsto (fun n => a * q ^ n / y) atTop (𝓝 (0 / y)) := hz.div_const y
    have h1 := hc.continuousAt.tendsto.comp hz
    have h2 := hc.continuousAt.tendsto.comp hzy
    simpa only [clearedIntegral, p, Function.comp_def] using
      ((((h1.mul h2).mul_const (qPochhammerInf b q)).mul_const
        (qPochhammerInf (b * y) q)).mul (tendsto_integral hq hp hreg))
  have hlim := (tendsto_qPochhammer (w := a * b) hq).mul htc
  simp only [← he] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Inverting the endpoint ratio exchanges the two parameters and reverses the integral. -/
private theorem integral_inv {q y : ℂ} (hy : y ≠ 0) (a b : ℂ) :
    integral q y⁻¹ (kernel q y⁻¹ b a) = -y⁻¹ * integral q y (kernel q y a b) := by
  have hK (t : ℂ) : kernel q y⁻¹ b a t = kernel q y a b (y * t) := by
    unfold kernel
    rw [div_inv_eq_mul, div_inv_eq_mul, show q * (y * t) / y = q * t by field_simp,
      show a * (y * t) / y = a * t by field_simp,
      show q * (y * t) = q * t * y by ring, show b * (y * t) = b * t * y by ring]
    ring
  simp only [integral, endpoint, hK, one_mul, ← mul_assoc, mul_inv_cancel₀ hy]
  field_simp
  ring

/-- Removing both parameters leaves a constant times the infinite product of their product. -/
private theorem clearedIntegral_eq_zero_parameters {q a b y : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0)
    (hden : QDenominatorRegular [a, b, b * y, a / y] q) :
    clearedIntegral q y a b = qPochhammerInf (a * b) q * integral q y (kernel q y 0 0) := by
  have hd : QDenominatorRegular [b, 0, 0 * y⁻¹, b / y⁻¹] q := by
    intro w hw n
    rcases (by simpa [div_inv_eq_mul] using hw : w = b ∨ w = 0 ∨ w = b * y) with rfl | rfl | rfl
    · exact hden _ (by simp) n
    · simp
    · exact hden _ (by simp) n
  have he := clearedIntegral_eq_shift_limit hq (inv_ne_zero hy) hd
  simp only [clearedIntegral, mul_zero, zero_mul, div_inv_eq_mul,
    qPochhammerInf_zero_param, mul_one, one_mul, integral_inv hy] at he
  have hb : clearedIntegral q y 0 b = integral q y (kernel q y 0 0) := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hy))
    simpa only [clearedIntegral, zero_div, qPochhammerInf_zero_param, one_mul,
      mul_left_comm, mul_comm] using he
  exact (clearedIntegral_eq_shift_limit hq hy hden).trans (congrArg (_ * ·) hb)

/-- When the grid endpoint is a positive power of the base, the initial terms vanish. -/
private theorem integral_zero_of_shifted_grid {q y : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0)
    (hzero : qPochhammerInf (q / y) q = 0) :
    integral q y (kernel q y 0 0) = 0 := by
  obtain ⟨m, hm⟩ := (qPochhammerInf_eq_zero_iff hq).mp hzero
  have hyq : y = q ^ (m + 1) := by
    rw [pow_succ']
    linear_combination (norm := (field_simp; ring)) -y * hm
  have hq0 : q ≠ 0 := by
    intro h
    exact hy (by simp [hyq, h])
  let K := kernel q y 0 0
  have hs : Summable (fun n : ℕ => K (q ^ n) * q ^ n) := by
    simpa only [K, pow_zero, one_mul] using
      summable_endpoint_moments (a := 0) (b := 0) (y := y) hq 1 0
  have hfin : (∑ j ∈ Finset.range (m + 1), K (q ^ j) * q ^ j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjm := Finset.mem_range.mp hj
    have hz : qPochhammerInf (q * q ^ j / y) q = 0 := by
      refine (qPochhammerInf_eq_zero_iff hq).mpr ⟨m - j, ?_⟩
      rw [hyq, div_mul_eq_mul_div, mul_assoc, ← pow_add, ← pow_succ',
        show j + (m - j) = m by omega, div_self (pow_ne_zero _ hq0)]
    simp only [K, kernel, hz, zero_mul, zero_div]
  have ht := hs.sum_add_tsum_nat_add (m + 1)
  rw [hfin, zero_add] at ht
  change (∑' n : ℕ, K (1 * q ^ n) * q ^ n) -
    y * (∑' n : ℕ, K (y * q ^ n) * q ^ n) = 0
  simp only [one_mul]
  rw [sub_eq_zero, ← ht, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Nat.add_comm n (m + 1), pow_add, ← hyq]
  ring

/-- The zero-parameter integral is the Jacobi product at the endpoint ratio. -/
private theorem integral_zero_eq_product {q y : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0) :
    integral q y (kernel q y 0 0) =
      qPochhammerInf q q * qPochhammerInf y q * qPochhammerInf (q / y) q := by
  by_cases hz : qPochhammerInf (q / y) q = 0
  · simp [hz, integral_zero_of_shifted_grid hq hy hz]
  by_cases hz' : qPochhammerInf (y * q) q = 0
  · have hzero : qPochhammerInf (q / y⁻¹) q = 0 := by simpa [div_inv_eq_mul, mul_comm] using hz'
    have he := integral_zero_of_shifted_grid hq (inv_ne_zero hy) hzero
    rw [integral_inv hy, mul_eq_zero] at he
    simp [he.resolve_left (neg_ne_zero.mpr (inv_ne_zero hy)), qPochhammerInf_shift hq (a := y), hz']
  have hqInf := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hnorm : ‖q * q‖ < 1 := by
    simpa only [pow_one] using norm_mul_pow_lt_one hq hq 1
  have hqSqInf := qPochhammerInf_ne_zero_of_norm_lt_one hnorm hq
  have hR : QDenominatorRegular [q, q, q * y, q / y] q := by
    intro w hw n hn
    have hW := (qPochhammerInf_eq_zero_iff hq).mpr ⟨n, hn⟩
    rcases (by simpa using hw : w = q ∨ w = q * y ∨ w = q / y) with rfl | rfl | rfl
    · exact hqInf hW
    · exact hz' (by rwa [mul_comm])
    · exact hz hW
  have hK (x : ℂ) (hx : x ∈ ({1, y} : Set ℂ)) (n : ℕ) :
      kernel q y q q (x * q ^ n) = 1 :=
    div_self (mul_ne_zero (denominator_ne_zero hq hR x hx n).1
      (denominator_ne_zero hq hR x hx n).2)
  have hi : integral q y (kernel q y q q) = (1 - y) / (1 - q) := by
    simp only [integral, endpoint, show ∀ n : ℕ, kernel q y q q (q ^ n) = 1 from
      fun n => by simpa only [one_mul] using hK 1 (by simp) n,
      hK y (by simp), one_mul,
      (hasSum_geometric_of_norm_lt_one hq).tsum_eq, sub_mul, div_eq_mul_inv]
  have he := clearedIntegral_eq_zero_parameters hq hy hR
  rw [clearedIntegral, hi, qPochhammerInf_shift hq (a := q), mul_comm q y] at he
  rw [qPochhammerInf_shift hq (a := q), qPochhammerInf_shift hq (a := y)]
  apply mul_left_cancel₀ hqSqInf
  linear_combination (norm := (field_simp [one_sub_ne_zero_of_norm_lt_one hq]; ring)) -he

end JacksonBeta

/-- The complex two-ended q-beta integral, with endpoint-series convergence. -/
@[dlmf 17.13.E1]
theorem jacksonBeta_integral (a b c d q : ℂ) (hq : ‖q‖<1)
    (hc : c≠0) (hd : d≠0) (hcd : c+d≠0)
    (hden : QDenominatorRegular [a,b,-b*c/d,-a*d/c] q) :
    Summable (fun n : ℕ => jacksonBetaKernel a b c d q (d*q^n)*q^n) ∧
    Summable (fun n : ℕ => jacksonBetaKernel a b c d q (-c*q^n)*q^n) ∧
    jacksonBetween q (-c) d (jacksonBetaKernel a b c d q) =
      (1-q) * qPochhammerInf q q * qPochhammerInf (a*b) q * c*d *
        qPochhammerInf (-c/d) q * qPochhammerInf (-d/c) q /
        (qPochhammerInf a q * qPochhammerInf b q * (c+d) *
          qPochhammerInf (-b*c/d) q * qPochhammerInf (-a*d/c) q) := by
  let y : ℂ := -c / d
  have hy : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hd
  have hA : a / y = -a * d / c := by dsimp only [y]; field_simp
  have hB : b * y = -b * c / d := by dsimp only [y]; ring
  have hc' : -c = d * y := by dsimp only [y]; field_simp
  have hR : QDenominatorRegular [a, b, b * y, a / y] q := by
    rw [hA, hB]
    exact hden
  have hK (t : ℂ) : jacksonBetaKernel a b c d q (d * t) = JacksonBeta.kernel q y a b t := by
    have hx (v : ℂ) : -(v * (d * t)) / c = v * t / y := by
      dsimp only [y]
      field_simp
    simp only [jacksonBetaKernel, JacksonBeta.kernel, neg_mul]
    rw [hx q, hx a,
      show q * (d * t) / d = q * t by field_simp,
      show b * (d * t) / d = b * t by field_simp]
  have hs (x : ℂ) :
      Summable (fun n : ℕ => JacksonBeta.kernel q y a b (x * q ^ n) * q ^ n) := by
    simpa only [pow_zero, one_mul] using
      JacksonBeta.summable_endpoint_moments (a := a) (b := b) (y := y) hq x 0
  have eD (n : ℕ) : jacksonBetaKernel a b c d q (d * q ^ n) =
      JacksonBeta.kernel q y a b (1 * q ^ n) := by rw [one_mul, hK]
  have eC (n : ℕ) : jacksonBetaKernel a b c d q (-c * q ^ n) =
      JacksonBeta.kernel q y a b (y * q ^ n) := by rw [hc', mul_assoc, hK]
  refine ⟨by simpa only [eD] using hs 1, by simpa only [eC] using hs y, ?_⟩
  have hI : jacksonBetween q (-c) d (jacksonBetaKernel a b c d q) =
      d * (1 - q) * JacksonBeta.integral q y (JacksonBeta.kernel q y a b) := by
    simp only [jacksonBetween, jacksonIntegral, eD, eC, JacksonBeta.integral,
      JacksonBeta.endpoint]
    rw [show -c * (1 - q) = d * y * (1 - q) by rw [hc']]
    ring
  have hprod := JacksonBeta.clearedIntegral_eq_zero_parameters hq hy hR
  rw [JacksonBeta.integral_zero_eq_product hq hy] at hprod
  have hP (w : ℂ) (hw : w ∈ [a, b, b * y, a / y]) : qPochhammerInf w q ≠ 0 :=
    qPochhammerInf_ne_zero hq fun n => sub_ne_zero.mpr (Ne.symm (hR w hw n))
  have hPa := hP a (by simp)
  have hPb := hP b (by simp)
  have hPA := hP (a / y) (by simp)
  have hPB := hP (b * y) (by simp)
  have hval : JacksonBeta.integral q y (JacksonBeta.kernel q y a b) =
      qPochhammerInf (a * b) q *
        (qPochhammerInf q q * qPochhammerInf y q * qPochhammerInf (q / y) q) /
        (qPochhammerInf a q * qPochhammerInf (a / y) q *
          qPochhammerInf b q * qPochhammerInf (b * y) q) := by
    apply eq_div_of_mul_eq (by positivity : _)
    rw [mul_comm]
    exact hprod
  have harg : -d / c = 1 / y := by dsimp only [y]; field_simp
  have hargShift : (1 / y) * q = q / y := by ring
  have hsplit := qPochhammerInf_shift hq (a := 1 / y)
  rw [hargShift, ← harg] at hsplit
  rw [hI, hval, hsplit, ← hB, ← hA]
  generalize qPochhammerInf (q / y) q = U
  generalize qPochhammerInf y q = V
  generalize qPochhammerInf (a * b) q = W
  generalize qPochhammerInf q q = Q
  generalize qPochhammerInf (a / y) q = A at hPA ⊢
  generalize qPochhammerInf (b * y) q = B at hPB ⊢
  generalize qPochhammerInf a q = C at hPa ⊢
  generalize qPochhammerInf b q = D at hPb ⊢
  change _ = (1 - q) * Q * W * c * d * V * ((1 - -d / c) * U) /
    (C * D * (c + d) * B * A)
  field_simp
  ring

/-- The q-Gamma normalization of the two-ended Jackson integral. -/
@[dlmf 17.13.E2]
theorem jacksonBeta_integral_qGamma (q : ℝ) (hq0 : 0<q) (hq1 : q<1)
    (α β c d : ℂ) (hα : 0<α.re) (hβ : 0<β.re)
    (hc : c≠0) (hd : d≠0) (hcd : c+d≠0)
    (hden : QDenominatorRegular [-((q:ℂ)^β)*c/d,-((q:ℂ)^α)*d/c] q) :
    Summable (fun n : ℕ => jacksonBetaKernel ((q:ℂ)^α) ((q:ℂ)^β) c d q (d*q^n)*q^n) ∧
    Summable (fun n : ℕ => jacksonBetaKernel ((q:ℂ)^α) ((q:ℂ)^β) c d q (-c*q^n)*q^n) ∧
    jacksonBetween q (-c) d (jacksonBetaKernel ((q:ℂ)^α) ((q:ℂ)^β) c d q) =
      DLMF.Gamma.qBeta q α β * (c*d/(c+d)) *
        qPochhammerInf (-c/d) q * qPochhammerInf (-d/c) q /
        (qPochhammerInf (-((q:ℂ)^β)*c/d) q * qPochhammerInf (-((q:ℂ)^α)*d/c) q) := by
  let Q : ℂ := q
  have hQ : ‖Q‖ < 1 := by simpa only [Q, norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hQ0 : Q ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have hQ1 : 1 - Q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hQ
  have hp (x : ℂ) (hx : 0 < x.re) : ‖Q ^ x‖ < 1 := by
    change ‖(q : ℂ) ^ x‖ < 1
    rw [norm_cpow_eq_rpow_re_of_pos hq0]
    exact Real.rpow_lt_one hq0.le hq1 hx
  have hnorm (x : ℂ) (hx : 0 < x.re) (n : ℕ) : Q ^ x * Q ^ n ≠ 1 :=
    Ne.symm (sub_ne_zero.mp (one_sub_ne_zero_of_norm_lt_one (norm_mul_pow_lt_one (hp x hx) hQ n)))
  have hR : QDenominatorRegular [Q ^ α, Q ^ β, -(Q ^ β) * c / d, -(Q ^ α) * d / c] Q := by
    intro w hw n
    rcases (by simpa using hw : w = Q ^ α ∨ w = Q ^ β ∨
      w = -(Q ^ β) * c / d ∨ w = -(Q ^ α) * d / c) with rfl | rfl | rfl | rfl
    · exact hnorm α hα n
    · exact hnorm β hβ n
    · exact hden _ (by simp [Q]) n
    · exact hden _ (by simp [Q]) n
  obtain ⟨ha, hb, he⟩ := jacksonBeta_integral (Q ^ α) (Q ^ β) c d Q hQ hc hd hcd hR
  refine ⟨ha, hb, he.trans ?_⟩
  have hf : (1 - Q) ^ (1 - α) * (1 - Q) ^ (1 - β) =
      (1 - Q) ^ (1 - (α + β)) * (1 - Q) := by
    calc
      _ = (1 - Q) ^ ((1 - α) + (1 - β)) := (cpow_add _ _ hQ1).symm
      _ = (1 - Q) ^ ((1 - (α + β)) + 1) := by congr 1; ring
      _ = _ := by rw [cpow_add _ _ hQ1, cpow_one]
  have hpq := qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have hpa := qPochhammerInf_ne_zero_of_norm_lt_one (hp α hα) hQ
  have hpb := qPochhammerInf_ne_zero_of_norm_lt_one (hp β hβ) hQ
  have hpc := qPochhammerInf_ne_zero_of_norm_lt_one (hp (α + β) (by simpa using add_pos hα hβ)) hQ
  have hn : (1 - Q) ^ (1 - (α + β)) ≠ 0 :=
    fun h => hQ1 ((cpow_eq_zero_iff _ _).mp h).1
  have hbeta : DLMF.Gamma.qBeta Q α β =
      (1 - Q) * qPochhammerInf Q Q * qPochhammerInf (Q ^ (α + β)) Q /
        (qPochhammerInf (Q ^ α) Q * qPochhammerInf (Q ^ β) Q) := by
    unfold DLMF.Gamma.qBeta qGamma
    generalize qPochhammerInf Q Q = P at hpq ⊢
    generalize qPochhammerInf (Q ^ α) Q = A at hpa ⊢
    generalize qPochhammerInf (Q ^ β) Q = B at hpb ⊢
    generalize qPochhammerInf (Q ^ (α + β)) Q = C at hpc ⊢
    generalize (1 - Q) ^ (1 - α) = X at hf ⊢
    generalize (1 - Q) ^ (1 - β) = Y at hf ⊢
    generalize (1 - Q) ^ (1 - (α + β)) = Z at hn hf ⊢
    field_simp
    linear_combination hf
  change _ = DLMF.Gamma.qBeta Q α β * _ * _ * _ / _
  rw [hbeta, cpow_add _ _ hQ0]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end DLMF.QHypergeometric
