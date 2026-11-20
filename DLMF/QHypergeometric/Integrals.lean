/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.QGamma
public import DLMF.QHypergeometric.Calculus
public import DLMF.QSeries.RamanujanPsi
public import DLMF.QHypergeometric.MellinBetaKernel
import DLMF.QSeries.Basic.ProductAnalyticity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# `q`-beta integrals (DLMF §17.13)

This file evaluates the two-ended and bilateral Jackson `q`-beta integrals and the ordinary
Mellin `q`-beta integral of DLMF §17.13.

## Main definitions

* `jacksonBetaKernel`: the two-ended Jackson `q`-beta kernel.
* `mellinQBetaValue`: the Gamma quotient of DLMF 17.13.3, filled at its removable points.

## Main results

* `jacksonBeta_integral`, `jacksonBeta_integral_qGamma`: the two-ended `q`-beta integral and
  its `q`-Gamma normalization (DLMF 17.13.1–17.13.2).
* `mellinQBeta_integral`: the ordinary Mellin `q`-beta integral (DLMF 17.13.3), with
  `mellinQBetaValue_eq` and `tendsto_mellinQBetaValue` for the filled Gamma quotient.
* `bilateralJacksonBeta_integral`: the bilateral Jackson `q`-beta integral (DLMF 17.13.4).

## Implementation notes

Finite and bilateral Jackson integrals reuse `QSeries.jacksonIntegral` through the adapters
in `DLMF.QHypergeometric.Calculus`. Every evaluated integral asserts convergence of its
defining series. For the two-ended integral, a telescoping first-moment formula gives a
shift recurrence after multiplication by the denominator products. Geometric convergence
then reduces the integral to the zero-parameter case. The ordinary Mellin integral asserts
Bochner integrability. The Gamma quotient of DLMF 17.13.3 is filled by its
complex-parameter limit at removable
positive-integer values of `α`; the literal totalized `0/0` would be false.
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

/-- The meromorphically interpreted Gamma quotient in the ordinary q-beta integral. -/
@[expose]
def mellinQBetaValue (q : ℝ) (α β : ℂ) : ℂ :=
  limUnder (𝓝[≠] α) (fun a : ℂ =>
    Complex.Gamma a * Complex.Gamma (1-a) * DLMF.QSeries.qGamma q β /
      (DLMF.QSeries.qGamma q (1-a) * DLMF.QSeries.qGamma q (a+β)))

/-- The q-Gamma function is continuous and nonzero on the right half-plane. -/
private lemma continuousAt_qGamma_and_ne_zero (q : ℝ) (hq0 : 0<q) (hq1 : q<1) (x : ℂ)
    (hx : 0<x.re) :
    ContinuousAt (DLMF.QSeries.qGamma (q:ℂ)) x ∧ DLMF.QSeries.qGamma (q:ℂ) x≠0 := by
  have hqn : ‖(q:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0]; exact hq1
  have hqc : (q:ℂ)≠0 := by exact_mod_cast hq0.ne'
  have hq1c : (1:ℂ)-q≠0 := one_sub_ne_zero_of_norm_lt_one hqn
  have hpow : ∀ y : ℂ, 0<y.re → ∀ n : ℕ, 1-(q:ℂ)^y*(q:ℂ)^n≠0 := by
    intro y hy n
    apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hq0,norm_pow]
    have h1 : q^y.re<1 := Real.rpow_lt_one hq0.le hq1 hy
    have h2 : ‖(q:ℂ)‖^n≤1 := pow_le_one₀ (norm_nonneg _) hqn.le
    calc q^y.re*‖(q:ℂ)‖^n≤q^y.re*1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ <1 := by simpa using h1
  have hA : qPochhammerInf (q:ℂ) (q:ℂ)≠0 := qPochhammerInf_ne_zero hqn fun n => by
    simpa using hpow 1 (by simp) n
  have hB : qPochhammerInf ((q:ℂ)^x) (q:ℂ)≠0 := qPochhammerInf_ne_zero hqn (hpow x hx)
  have hcB : ContinuousAt (fun y : ℂ => qPochhammerInf ((q:ℂ)^y) (q:ℂ)) x :=
    ((qPochhammerInf_analytic hqn ((q:ℂ)^x) (Set.mem_univ _)).continuousAt).comp
      (continuousAt_const_cpow hqc)
  refine ⟨?_,?_⟩
  · unfold DLMF.QSeries.qGamma
    exact (continuousAt_const.div hcB hB).mul
      ((continuousAt_const_cpow hq1c).comp (continuousAt_const.sub continuousAt_id))
  · unfold DLMF.QSeries.qGamma
    exact mul_ne_zero (div_ne_zero hA hB) fun h => hq1c ((cpow_eq_zero_iff _ _).mp h).1

/-- On its initial regular strip the filled value is the printed Gamma quotient. -/
@[dlmf 17.13.E3]
theorem mellinQBetaValue_eq (q : ℝ) (hq0 : 0<q) (hq1 : q<1)
    (α β : ℂ) (hα0 : 0<α.re) (hα1 : α.re<1) (hβ : 0<β.re) :
    mellinQBetaValue q α β =
      Complex.Gamma α * Complex.Gamma (1-α) * DLMF.QSeries.qGamma q β /
        (DLMF.QSeries.qGamma q (1-α) * DLMF.QSeries.qGamma q (α+β)) := by
  have h1 := continuousAt_qGamma_and_ne_zero q hq0 hq1 (1-α) (by simp; linarith)
  have h2 := continuousAt_qGamma_and_ne_zero q hq0 hq1 (α+β) (by simp; linarith)
  have hG1 : ∀ m : ℕ, α≠-m := fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0:ℝ)≤m)]
  have hG2 : ∀ m : ℕ, 1-α≠-m := fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0:ℝ)≤m)]
  have hc : ContinuousAt
      (fun a : ℂ => Complex.Gamma a * Complex.Gamma (1-a) * DLMF.QSeries.qGamma q β /
      (DLMF.QSeries.qGamma q (1-a) * DLMF.QSeries.qGamma q (a+β))) α := by
    refine ((((Complex.differentiableAt_Gamma α hG1).continuousAt).mul
      (((Complex.differentiableAt_Gamma (1-α) hG2).continuousAt).comp
        (continuousAt_const.sub continuousAt_id))).mul continuousAt_const).div
      ((h1.1.comp (continuousAt_const.sub continuousAt_id)).mul
        (ContinuousAt.comp (x:=α) (f:=fun a : ℂ => a+β) h2.1
            (continuousAt_id.add continuousAt_const))) (mul_ne_zero h1.2 h2.2)
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- `(a q^n;q)_∞ = (a;q)_∞ / (a;q)_n` for every integer `n`, when `(a;q)_∞ ≠ 0`. -/
private lemma qPochhammerInf_mul_zpow {a q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha : ∀ k : ℤ, 1 - a * q ^ k ≠ 0) (n : ℤ) :
    qPochhammerInf (a * q ^ n) q = qPochhammerInf a q / qPochhammerInt a q n := by
  rcases n with k | m
  · have hk : qPochhammer a q k ≠ 0 := qPochhammer_ne_zero_of_factors hq
      (fun j => by simpa using ha j) k
    rw [Int.ofNat_eq_natCast, zpow_natCast, qPochhammerInt_natCast,
      qPochhammerInf_mul_qPochhammer hq (a := a) k]
    field_simp
  · have hsplit := qPochhammerInf_mul_qPochhammer hq (a := a * (q ^ (m + 1))⁻¹) (m + 1)
    have hbq : a * (q ^ (m + 1))⁻¹ * q ^ (m + 1) = a := by field_simp
    rw [hbq] at hsplit
    have hqi : q ^ (-((m : ℤ) + 1)) = (q ^ (m + 1))⁻¹ := by rw [zpow_neg]; norm_cast
    rw [zpow_negSucc, qPochhammerInt_negSucc, hqi, hsplit, div_inv_eq_mul]
    ring

/-- The bilateral Jackson q-beta integral with a general nonzero scale. -/
@[dlmf 17.13.E4]
theorem bilateralJacksonBeta_integral (q : ℝ) (hq0 : 0<q) (hq1 : q<1)
    (α β c : ℂ) (hα : 0<α.re) (hβ : 0<β.re) (hc : c≠0)
    (hden : ∀ k : ℤ, c≠ -((q:ℂ)^k)) :
    let f := fun t : ℂ => t^(α-1) *
      qPochhammerInf (-c*t*(q:ℂ)^(α+β)) q / qPochhammerInf (-c*t) q
    Summable (fun n : ℤ => (q:ℂ)^n * f ((q:ℂ)^n)) ∧
    jacksonBilateral q f =
      DLMF.Gamma.qBeta q α β * qPochhammerInf (-c*(q:ℂ)^α) q *
        qPochhammerInf (-(q:ℂ)^(1-α)/c) q /
        (qPochhammerInf (-c) q * qPochhammerInf (-(q:ℂ)/c) q) := by
  intro f
  have hqc0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hqn : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hnpow : ∀ s : ℂ, ‖(q : ℂ) ^ s‖ = q ^ s.re := fun s =>
    Complex.norm_cpow_eq_rpow_re_of_pos hq0 s
  set z : ℂ := (q : ℂ) ^ α with hz
  set b : ℂ := -c * (q : ℂ) ^ (α + β) with hb
  have hz0 : z ≠ 0 := by simp [hz, hqc0]
  have hzn : ‖z‖ < 1 := by rw [hz, hnpow]; exact Real.rpow_lt_one hq0.le hq1 hα
  have ha0 : -c ≠ 0 := neg_ne_zero.mpr hc
  have ha : ∀ n : ℕ, -c ≠ (q : ℂ) ^ (n + 1) := fun n h => hden ((n + 1 : ℕ) : ℤ) (by
    rw [zpow_natCast, ← h, neg_neg])
  have hbaz : ‖b‖ < ‖-c * z‖ := by
    rw [hb, hz, norm_mul, norm_mul, hnpow, hnpow, add_re]
    refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.mpr ha0)
    rw [Real.rpow_add hq0]
    exact mul_lt_of_lt_one_right (Real.rpow_pos_of_pos hq0 _) (Real.rpow_lt_one hq0.le hq1 hβ)
  have hfac : ∀ k : ℤ, 1 - (-c) * (q : ℂ) ^ k ≠ 0 := fun k h => hden (-k) (by
    have hk : (q : ℂ) ^ k ≠ 0 := zpow_ne_zero _ hqc0
    rw [zpow_neg]; field_simp; linear_combination h)
  have hAinf : qPochhammerInf (-c) q ≠ 0 := qPochhammerInf_ne_zero hqn (fun k => by
    simpa using hfac k)
  -- the summand
  have hterm : ∀ n : ℤ, (q : ℂ) ^ n * f ((q : ℂ) ^ n) =
      RamanujanPsi.term (-c) q z b n / qPochhammerInf (-c) q := by
    intro n
    have hpow : ((q : ℂ) ^ n) ^ (α - 1) = ((q : ℂ) ^ (α - 1)) ^ n := by
      have hqn0 : ((q : ℂ) ^ n) ≠ 0 := zpow_ne_zero _ hqc0
      rw [Complex.cpow_def_of_ne_zero hqn0, Complex.cpow_def_of_ne_zero hqc0,
        ← Complex.exp_int_mul, ← Complex.ofReal_zpow, ← Complex.ofReal_log (zpow_pos hq0 n).le,
        Real.log_zpow, ← Complex.ofReal_log hq0.le]
      push_cast
      ring_nf
    have hinf := qPochhammerInf_mul_zpow hqc0 hqn hfac n
    have hcn : qPochhammerInt (-c) q n ≠ 0 := by
      intro h0
      have hne : qPochhammerInf (-c * (q : ℂ) ^ n) q ≠ 0 := qPochhammerInf_ne_zero hqn
        (fun j => by
          have := hfac (n + j)
          rwa [zpow_add₀ hqc0, zpow_natCast, ← mul_assoc] at this)
      rw [hinf, h0, div_zero] at hne
      exact hne rfl
    have hzq : ((q : ℂ) ^ (α - 1)) ^ n * (q : ℂ) ^ n = z ^ n := by
      have h := Complex.cpow_add (α - 1) 1 hqc0
      rw [Complex.cpow_one, sub_add_cancel] at h
      rw [← mul_zpow, hz, ← h]
    have hbq : -c * (q : ℂ) ^ n * (q : ℂ) ^ (α + β) = b * (q : ℂ) ^ n := by rw [hb]; ring
    simp only [f]
    rw [hpow, hbq, hinf]
    unfold RamanujanPsi.term
    rw [← hzq]
    field_simp
  have hsum := RamanujanPsi.summable_term hqc0 hqn ha0 ha hz0 hzn hbaz
  have hval := RamanujanPsi.tsum_term_eq_prodSide hqc0 hqn ha0 ha hz0 hzn hbaz
  have hS : Summable (fun n : ℤ => (q:ℂ)^n * f ((q:ℂ)^n)) := by
    simpa only [hterm] using hsum.div_const (qPochhammerInf (-c) q)
  refine ⟨hS, ?_⟩
  unfold jacksonBilateral
  rw [tsum_congr hterm, tsum_div_const, hval]
  unfold RamanujanPsi.prodSide DLMF.Gamma.qBeta qGamma
  have e1 : b / -c = (q : ℂ) ^ (α + β) := by rw [hb]; field_simp
  have e2 : (q : ℂ) / (-c * z) = -(q : ℂ) ^ (1 - α) / c := by
    rw [hz, Complex.cpow_sub _ _ hqc0, Complex.cpow_one]; field_simp
  have e3 : b / (-c * z) = (q : ℂ) ^ β := by
    have hqa : (q : ℂ) ^ α ≠ 0 := by simp [hqc0]
    rw [hb, hz, Complex.cpow_add _ _ hqc0]; field_simp
  have e4 : (q : ℂ) / -c = -(q : ℂ) / c := by ring
  rw [e1, e2, e3, e4, hz]
  have h1q : (1 : ℂ) - q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hqn
  have hpw : (1 - (q : ℂ)) ^ (1 - α) * (1 - (q : ℂ)) ^ (1 - β) =
      (1 - (q : ℂ)) ^ (1 - (α + β)) * (1 - q) := by
    rw [← Complex.cpow_add _ _ h1q]
    conv_rhs => rw [show (1 - (q : ℂ)) ^ (1 - (α + β)) * (1 - q) =
      (1 - (q : ℂ)) ^ (1 - (α + β)) * (1 - q) ^ (1 : ℂ) by rw [Complex.cpow_one]]
    rw [← Complex.cpow_add _ _ h1q]
    ring_nf
  have hpos : ∀ s : ℂ, 0 < s.re → qPochhammerInf ((q : ℂ) ^ s) q ≠ 0 := fun s hs =>
    qPochhammerInf_ne_zero_of_norm_lt_one (by rw [hnpow]; exact Real.rpow_lt_one hq0.le hq1 hs) hqn
  have hA := hpos α hα
  have hB := hpos β hβ
  have hAB := hpos (α + β) (by simp; linarith)
  have hQ : qPochhammerInf (q : ℂ) q ≠ 0 := by
    simpa using hpos 1 (by simp)
  have hQA : qPochhammerInf (-(q : ℂ) / c) q ≠ 0 := by
    rw [← e4]; exact RamanujanPsi.qPochhammerInf_q_div_ne_zero hqn ha0 ha
  have hc1 : ∀ s : ℂ, (1 - (q : ℂ)) ^ s ≠ 0 := fun s => by
    simp [h1q]
  have hc2 := hc1 (1 - α)
  have hc3 := hc1 (1 - β)
  have hc4 := hc1 (1 - (α + β))
  generalize qPochhammerInf (q : ℂ) q = Q at *
  generalize qPochhammerInf ((q : ℂ) ^ (α + β)) q = PAB at *
  generalize qPochhammerInf ((q : ℂ) ^ α) q = PA at *
  generalize qPochhammerInf ((q : ℂ) ^ β) q = PB at *
  generalize qPochhammerInf (-c * (q : ℂ) ^ α) q = X at *
  generalize qPochhammerInf (-(q : ℂ) ^ (1 - α) / c) q = Y at *
  generalize qPochhammerInf (-(q : ℂ) / c) q = W at *
  generalize qPochhammerInf (-c) q = V at *
  generalize (1 - (q : ℂ)) ^ (1 - α) = R1 at *
  generalize (1 - (q : ℂ)) ^ (1 - β) = R2 at *
  generalize (1 - (q : ℂ)) ^ (1 - (α + β)) = R3 at *
  field_simp
  linear_combination (-(X * Y)) * hpw

open scoped Real in
/-- The Gamma quotient has a genuine removable limit, including positive integer alpha. -/
@[dlmf 17.13.E3]
theorem tendsto_mellinQBetaValue (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (α β : ℂ) (hα : 0 < α.re) (hβ : 0 < β.re) :
    Tendsto (fun a : ℂ =>
      Complex.Gamma a * Complex.Gamma (1-a) * DLMF.QSeries.qGamma q β /
        (DLMF.QSeries.qGamma q (1-a) * DLMF.QSeries.qGamma q (a+β)))
      (𝓝[≠] α) (𝓝 (mellinQBetaValue q α β)) := by
  have hqc0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hqn : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have h1q : (1 : ℂ) - q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hqn
  have hP := qPochhammerInf_analytic hqn
  have hQ : qPochhammerInf (q : ℂ) q ≠ 0 := qPochhammerInf_ne_zero hqn fun n => by
    simpa [← pow_succ'] using one_sub_ne_zero_of_norm_lt_one (norm_pow (q : ℂ) (n + 1) ▸
      pow_lt_one₀ (norm_nonneg _) hqn (Nat.succ_ne_zero n))
  -- the entire factor
  let E : ℂ → ℂ := fun a => qGamma q β * (qPochhammerInf ((q : ℂ) ^ (1 - a)) q *
    (qPochhammerInf (q : ℂ) q * (1 - (q : ℂ)) ^ (1 - (1 - a)))⁻¹) * (qGamma q (a + β))⁻¹
  have hinv : ∀ x : ℂ, (qGamma q x)⁻¹ =
      qPochhammerInf ((q : ℂ) ^ x) q * (qPochhammerInf (q : ℂ) q * (1 - (q : ℂ)) ^ (1 - x))⁻¹ := by
    intro x; unfold qGamma; rw [mul_inv, inv_div, mul_inv]; ring
  have hg : ∀ a : ℂ, Complex.Gamma a * Complex.Gamma (1-a) * qGamma q β /
      (qGamma q (1-a) * qGamma q (a+β)) = π / Complex.sin (π * a) * E a := by
    intro a
    rw [Complex.Gamma_mul_Gamma_one_sub]
    simp only [E, ← hinv]
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hE : DifferentiableAt ℂ E α := by
    have hpos : qPochhammerInf ((q : ℂ) ^ (α + β)) q ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one (by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
        exact Real.rpow_lt_one hq0.le hq1 (by simp; linarith)) hqn
    have hG : DifferentiableAt ℂ (fun a => qGamma q (a + β)) α := by
      unfold qGamma
      have h1 : DifferentiableAt ℂ (fun a : ℂ => qPochhammerInf ((q : ℂ) ^ (a + β)) q) α :=
        (hP _ (mem_univ _)).differentiableAt.comp α
          ((differentiableAt_id.add_const β).const_cpow (Or.inl hqc0))
      have h2 : DifferentiableAt ℂ (fun a : ℂ => (1 - (q : ℂ)) ^ (1 - (a + β))) α :=
        (differentiableAt_const _ |>.sub (differentiableAt_id.add_const β)).const_cpow
          (Or.inl h1q)
      exact ((differentiableAt_const _).div h1 hpos).mul h2
    have hGne : qGamma q (α + β) ≠ 0 := by
      unfold qGamma
      exact mul_ne_zero (div_ne_zero hQ hpos) (by simp [h1q])
    refine ((differentiableAt_const _).mul ?_).mul (hG.inv hGne)
    refine DifferentiableAt.mul ?_ (DifferentiableAt.inv ?_ ?_)
    · exact (hP _ (mem_univ _)).differentiableAt.comp α
        ((differentiableAt_const _ |>.sub differentiableAt_id).const_cpow (Or.inl hqc0))
    · exact (differentiableAt_const _).mul ((differentiableAt_const _ |>.sub
        (differentiableAt_const _ |>.sub differentiableAt_id)).const_cpow (Or.inl h1q))
    · exact mul_ne_zero hQ (by simp [h1q])
  suffices h : ∃ L, Tendsto (fun a : ℂ => π / Complex.sin (π * a) * E a) (𝓝[≠] α) (𝓝 L) by
    obtain ⟨L, hL⟩ := h
    have hL' : Tendsto (fun a : ℂ => Complex.Gamma a * Complex.Gamma (1-a) * qGamma q β /
        (qGamma q (1-a) * qGamma q (a+β))) (𝓝[≠] α) (𝓝 L) := by
      simpa only [hg] using hL
    exact tendsto_nhds_limUnder ⟨L, hL'⟩
  let S : ℂ → ℂ := fun a => Complex.sin (π * a)
  have hS : DifferentiableAt ℂ S α :=
    (differentiableAt_id.const_mul (π : ℂ)).csin
  by_cases hs : Complex.sin (π * α) = 0
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
    have hαk : α = k := by
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      apply mul_left_cancel₀ hπ; rw [hk]; ring
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < k := by simpa [hαk] using hα
      exact_mod_cast this
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    have hE0 : E α = 0 := by
      have hz : qPochhammerInf ((q : ℂ) ^ (1 - α)) q = 0 := by
        rw [qPochhammerInf_mul_qPochhammer hqn (m + 1), qPochhammer_succ]
        have : (q : ℂ) ^ (1 - α) * (q : ℂ) ^ m = 1 := by
          rw [hαk, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hqc0]
          push_cast; ring_nf; simp
        simp [this]
      simp [E, hz]
    have hdS : deriv S α ≠ 0 := by
      have : deriv S α = π * Complex.cos (π * α) := by
        have h := (((hasDerivAt_id α).const_mul (π : ℂ)).csin).deriv
        simp only [S]
        rw [show (fun a : ℂ => Complex.sin (π * a)) = fun a => Complex.sin (π * id a) from rfl, h]
        simp only [id]; ring
      rw [this]
      refine mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) ?_
      intro h
      have h2 := Complex.sin_sq_add_cos_sq (π * α)
      rw [hs, h] at h2
      norm_num at h2
    refine ⟨π * deriv E α / deriv S α, ?_⟩
    have h1 := (continuousAt_dslope_same.mpr hE).tendsto.mono_left (nhdsWithin_le_nhds (s := {α}ᶜ))
    have h2 := (continuousAt_dslope_same.mpr hS).tendsto.mono_left (nhdsWithin_le_nhds (s := {α}ᶜ))
    rw [dslope_same] at h1 h2
    refine ((h1.const_mul (π : ℂ)).div h2 hdS).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : a ≠ α := ha
    have hsub : a - α ≠ 0 := sub_ne_zero.mpr ha'
    simp only [Pi.div_apply]
    rw [dslope_of_ne _ ha', dslope_of_ne _ ha', slope_def_field, slope_def_field, hE0]
    simp only [S, hs, sub_zero]
    field_simp
  · refine ⟨π / Complex.sin (π * α) * E α, ?_⟩
    exact ((continuousAt_const.div hS.continuousAt hs).mul hE.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds

/-- The ordinary Mellin q-beta integral, including the removable integer-alpha cases. -/
@[dlmf 17.13.E3]
theorem mellinQBeta_integral (q : ℝ) (hq0 : 0<q) (hq1 : q<1)
    (α β : ℂ) (hα : 0<α.re) (hβ : 0<β.re) :
    let f := fun t : ℝ => (t:ℂ)^(α-1) *
      qPochhammerInf (-(t:ℂ)*(q:ℂ)^(α+β)) q / qPochhammerInf (-(t:ℂ)) q
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t) = mellinQBetaValue q α β := by
  intro f
  let Q : ℂ := q
  let s := α + β
  let K := MellinBeta.kernel q (Q ^ s)
  let M := mellin K
  let S (a : ℂ) := Complex.sin (Real.pi * a)
  let P (z : ℂ) := qPochhammerInf (Q ^ z) Q
  let U (a : ℂ) := P (a + β) * P (s - a) / (P s * P β)
  have hsα : α.re < s.re := by simp only [s, add_re]; linarith
  have hq : ‖Q‖ < 1 := by simpa only [Q, norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hq0' : Q ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have hq1' : 1 - Q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq
  have hP (z : ℂ) (hz : 0 < z.re) : P z ≠ 0 := by
    have hn : ‖(q : ℂ) ^ z‖ < 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos hq0]
      exact Real.rpow_lt_one hq0.le hq1 hz
    exact qPochhammerInf_ne_zero_of_norm_lt_one hn hq
  have hPq := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hPs := hP s (hα.trans hsα)
  have hPβ := hP β hβ
  have hM : MellinConvergent K α ∧ AnalyticAt ℂ M α :=
    MellinBeta.mellinConvergent_and_analyticAt_kernel hq0 hq1 hα hsα
  have hf (t : ℝ) : f t = (t : ℂ) ^ (α - 1) * K t := by
    dsimp only [f, K, MellinBeta.kernel]
    rw [mul_div_assoc, show -(t : ℂ) * (q : ℂ) ^ (α + β) = -(Q ^ s * (t : ℂ)) by
      dsimp only [Q, s]; ring]
  refine ⟨?_, ?_⟩
  · rw [show f = _ from funext hf]
    simpa only [MellinConvergent, smul_eq_mul] using hM.1
  rw [show (∫ t in Ioi (0 : ℝ), f t) = M α by simp only [hf, M, mellin, smul_eq_mul]]
  have hform (a : ℂ) (ha : S a ≠ 0) :
      Complex.Gamma a * Complex.Gamma (1 - a) * qGamma q β /
        (qGamma q (1 - a) * qGamma q (a + β)) =
        (Real.pi : ℂ) * (P (1 - a) * P (a + β)) / (S a * qPochhammerInf Q Q * P β) := by
    have hpow : (1 - Q) ^ (1 - β) * (1 - Q) ^ ((1 - a) - 1) * (1 - Q) ^ (a + β - 1) = 1 := by
      rw [← cpow_add _ _ hq1', ← cpow_add _ _ hq1']
      rw [show 1 - β + (1 - a - 1) + (a + β - 1) = 0 by ring, cpow_zero]
    change Complex.Gamma a * Complex.Gamma (1 - a) * qGamma Q β /
        (qGamma Q (1 - a) * qGamma Q (a + β)) = _
    rw [Complex.Gamma_mul_Gamma_one_sub, div_eq_mul_inv, mul_inv_rev,
      inv_qGamma_eq_product, inv_qGamma_eq_product]
    change (Real.pi : ℂ) / S a *
        (qPochhammerInf Q Q / P β * (1 - Q) ^ (1 - β)) *
          (P (a + β) / qPochhammerInf Q Q * (1 - Q) ^ (a + β - 1) *
            (P (1 - a) / qPochhammerInf Q Q * (1 - Q) ^ (1 - a - 1))) = _
    generalize qPochhammerInf Q Q = A at hPq ⊢
    generalize P β = B at hPβ ⊢
    generalize S a = T at ha ⊢
    generalize (1 - Q) ^ (1 - β) = X at hpow ⊢
    generalize (1 - Q) ^ (1 - a - 1) = Y at hpow ⊢
    generalize (1 - Q) ^ (a + β - 1) = Z at hpow ⊢
    field_simp
    linear_combination P (1 - a) * P (a + β) * hpow
  have hPc : Continuous P :=
    (differentiable_qPochhammerInf_left hq).continuous.comp (continuous_const_cpow' hq0')
  have hU : ContinuousAt U α := by
    exact ((hPc.continuousAt.comp (continuousAt_id.add continuousAt_const)).mul
      (hPc.continuousAt.comp (continuousAt_const.sub continuousAt_id))).div_const _
  have hUα : U α = 1 := by
    dsimp only [U]
    rw [show s - α = β by dsimp only [s]; ring, div_self (mul_ne_zero hPs hPβ)]
  let E : Set ℂ := range (fun k : ℤ => (k : ℂ)) ∪ {α}
  let l := 𝓝[Eᶜ] α
  have hl : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (((Set.countable_range _).union (Set.countable_singleton _)).dense_compl ℂ α)
  have hlP : l ≤ 𝓝[≠] α := nhdsWithin_mono _ (fun x hx he => hx (Or.inr he))
  have hMT : Tendsto (fun a => M a * U a) l (𝓝 (M α)) := by
    simpa only [hUα, mul_one] using
      (hM.2.continuousAt.tendsto.mul hU.tendsto).mono_left nhdsWithin_le_nhds
  have hGT := (tendsto_mellinQBetaValue q hq0 hq1 α β hα hβ).mono_left hlP
  apply tendsto_nhds_unique hMT
  apply hGT.congr'
  have hOpen : IsOpen {a : ℂ | 0 < a.re ∧ a.re < s.re} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  filter_upwards [nhdsWithin_le_nhds (hOpen.mem_nhds (show 0 < α.re ∧ α.re < s.re from
    ⟨hα, hsα⟩)), self_mem_nhdsWithin (s := Eᶜ)] with a ha hEa
  have hsa : 0 < (s - a).re := by rw [sub_re]; exact sub_pos.mpr ha.2
  have hsine : S a ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := Complex.sin_eq_zero_iff.mp h
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have haj : a = (j : ℂ) := mul_left_cancel₀ hπ (by rw [hj]; ring)
    exact hEa (Or.inl ⟨j, haj.symm⟩)
  have hm := MellinBeta.sin_mul_mellin_kernel hq0 hq1 (s := s) ha.1 ha.2
  have hMval : M a = (Real.pi : ℂ) * (P s * P (1 - a)) /
      (qPochhammerInf Q Q * P (s - a)) / S a := by
    apply eq_div_of_mul_eq hsine
    rw [mul_comm]
    exact hm
  rw [hform a hsine, hMval]
  dsimp only [U]
  have hPsa := hP (s - a) hsa
  generalize P s = A at hPs ⊢
  generalize P (s - a) = B at hPsa ⊢
  generalize P β = C at hPβ ⊢
  generalize qPochhammerInf Q Q = D at hPq ⊢
  generalize S a = T at hsine ⊢
  field_simp

end DLMF.QHypergeometric
