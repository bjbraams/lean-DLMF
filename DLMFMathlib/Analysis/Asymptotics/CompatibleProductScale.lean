/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Products on compatible asymptotic scales

Olver, *Asymptotics and Special Functions*, Chapter 1, §10, pp. 24–26.
Multiplication is asserted only when the scale has the displayed
multiplicative compatibility; it is not an arbitrary-scale rule. Compatibility reduces the
scale to powers of its first term, so the proof reuses the formal power-series product
theorem `HasAsymptoticPowerSeries.mul` and Mathlib's antidiagonal coefficient formula.
-/

public section

open Filter Finset
open scoped Topology

namespace Asymptotics

/-- Cauchy multiplication on a multiplicatively compatible asymptotic scale.
Olver, Chapter 1, §10. -/
theorem HasAsymptoticExpansion.mul_of_compatible_scale {α K : Type*} [NormedField K]
    {l : Filter α} {φ : ℕ → α → K} {a b : ℕ → K} {f g : α → K}
    (hφ : IsAsymptoticScale l φ) (hzero : φ 0 =ᶠ[l] fun _ => 1)
    (hmul : ∀ i j, (fun x => φ i x * φ j x) =ᶠ[l] φ (i + j))
    (hf : HasAsymptoticExpansion l φ a f) (hg : HasAsymptoticExpansion l φ b g) :
    HasAsymptoticExpansion l φ
      (fun n => ∑ j ∈ range (n + 1), a j * b (n - j)) (fun x => f x * g x) := by
  have hpow (n : ℕ) : φ n =ᶠ[l] (fun x => φ 1 x ^ n) := by
    induction n with
    | zero => simpa only [pow_zero] using hzero
    | succ n ih =>
      filter_upwards [hmul n 1, ih] with x hx hxn
      rw [← hx, hxn, pow_succ]
  have hw : Tendsto (φ 1) l (𝓝 0) :=
    (isLittleO_one_iff K).mp ((hφ 0).congr' EventuallyEq.rfl hzero)
  have hf' : HasAsymptoticPowerSeries l (φ 1) (PowerSeries.mk a) f := by
    simpa only [HasAsymptoticPowerSeries, PowerSeries.coeff_mk] using hf.congr_scale hpow
  have hg' : HasAsymptoticPowerSeries l (φ 1) (PowerSeries.mk b) g := by
    simpa only [HasAsymptoticPowerSeries, PowerSeries.coeff_mk] using hg.congr_scale hpow
  have h := (hf'.mul hw hg').congr_scale (fun n => (hpow n).symm)
  refine h.congr_coeff fun n => ?_
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  exact Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j) n

end Asymptotics
