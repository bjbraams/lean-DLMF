/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion

/-!
# Asymptotic power series from a cofinal set of truncations

For a fixed formal power series and a scalar variable tending to zero, estimates at arbitrarily
large truncation orders imply the estimates at every order. In particular, it suffices to prove
estimates at only the even or only the odd orders. A finite polynomial tail supplies each
intermediate order.

`HasAsymptoticPowerSeries.of_cofinal_remainders` applies along any filter over any normed
field. It uses the polynomial remainder bounds from the asymptotic-series algebra.
-/

public noncomputable section

open Filter Finset PowerSeries
open scoped Topology

namespace Asymptotics

variable {α K : Type*} [NormedField K] {l : Filter α} {w f : α → K} {P : K⟦X⟧}

/-- Bounds at arbitrarily large truncation orders imply every remainder bound of an
asymptotic power series when its scalar variable tends to zero. -/
theorem HasAsymptoticPowerSeries.of_cofinal_remainders (hw : Tendsto w l (𝓝 0))
    (h : ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧
      (fun x => f x - (trunc M P).eval (w x)) =O[l] (fun x => w x ^ M)) :
    HasAsymptoticPowerSeries l w P f := by
  apply HasAsymptoticPowerSeries.of_remainder
  intro N
  obtain ⟨M, hNM, hM⟩ := h N
  have hpow : (fun x => w x ^ M) =O[l] (fun x => w x ^ N) := by
    have hb : (fun x => w x ^ (M - N)) =O[l] (fun _ => (1 : K)) :=
      (hw.pow (M - N)).isBigO_one K
    have he := (isBigO_refl (fun x => w x ^ N) l).mul hb
    simpa only [← pow_add, Nat.add_sub_of_le hNM, mul_one] using he
  have htail : (fun x => (trunc M P - trunc N P).eval (w x)) =O[l] (fun x => w x ^ N) := by
    apply AsymptoticInversion.isBigO_eval_of_coeff_eq_zero hw
    intro n hn
    simp only [Polynomial.coeff_sub, coeff_trunc, hn, hn.trans_le hNM, ↓reduceIte, sub_self]
  refine ((hM.trans hpow).add htail).congr_left ?_
  intro x
  simp only [Polynomial.eval_sub]
  ring

end Asymptotics
