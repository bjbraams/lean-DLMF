/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.TurningPointCoordinates
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import DLMFMathlib.Analysis.Calculus.SecondDerivative
import DLMFMathlib.Analysis.Analytic.EulerPrimitive
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv


import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Power-normalized Liouville coordinates

A zero or simple pole has an analytic normalized coordinate. At an even higher
pole the residue of the square-root differential is an additional obstruction;
its vanishing is retained explicitly. The formal comparison recurrences below
are valid on punctured branch domains before imposing removability constraints.
Source: Olver, *Asymptotics and Special Functions*, Chapter 12,
§14, (14.08)–(14.15), pp. 476–477.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace Complex

set_option maxHeartbeats 800000 in
/-- A normalized analytic Euler primitive supplies a power Liouville coordinate whenever
its integer exponent differs from `-2`. The prescribed nonzero derivative selects the
coordinate branch, and its inverse is analytic near zero. -/
theorem exists_analytic_power_liouville_coordinate_of_euler_primitive
    {F g J : ℂ → ℂ} {z₀ d : ℂ} {m : ℤ}
    (hmq : m + 2 ≠ 0) (hFzero : F z₀ ≠ 0) (hd : d ^ (m + 2) = F z₀)
    (hJ : AnalyticAt ℂ J z₀) (hJ0 : J z₀ = 1)
    (hgsq : (fun z => g z ^ 2) =ᶠ[𝓝 z₀] (fun z => F z / F z₀))
    (hEuler : (fun z => (z - z₀) * deriv J z + (((m : ℂ) + 2) / 2) * J z)
      =ᶠ[𝓝 z₀] (fun z => (((m : ℂ) + 2) / 2) * g z)) :
    ∃ zeta X ratio : ℂ → ℂ,
      AnalyticAt ℂ zeta z₀ ∧ AnalyticAt ℂ X 0 ∧ AnalyticAt ℂ ratio z₀ ∧
      zeta z₀ = 0 ∧ deriv zeta z₀ = d ∧ ratio z₀ = d ∧ X 0 = z₀ ∧
      (fun z => zeta z) =ᶠ[𝓝 z₀] (fun z => (z - z₀) * ratio z) ∧
      (fun z => deriv zeta z ^ 2 * zeta z ^ m) =ᶠ[𝓝[≠] z₀]
        (fun z => (z - z₀) ^ m * F z) ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun z => X (zeta z)) =ᶠ[𝓝 z₀] id := by
  let q : ℂ := (m : ℂ) + 2
  have hq : q ≠ 0 := by dsimp only [q]; exact_mod_cast hmq
  have hdne : d ≠ 0 := by
    intro hzero
    rw [hzero, zero_zpow (m + 2) hmq] at hd
    exact hFzero hd.symm
  let V := fun z => J z ^ (2 / q)
  have hV : AnalyticAt ℂ V z₀ := hJ.cpow analyticAt_const (by rw [hJ0]; simp)
  have hV0 : V z₀ = 1 := by simp [V, hJ0]
  have hVpow (z : ℂ) : V z ^ (m + 2) = J z ^ 2 := by
    dsimp only [V]
    rw [← cpow_mul_int]
    have hc : (2 / q) * ((m + 2 : ℤ) : ℂ) = 2 := by
      rw [show ((m + 2 : ℤ) : ℂ) = q by simp [q]]
      exact div_mul_cancel₀ 2 hq
    rw [hc, cpow_two]
  let ratio := fun z => d * V z
  let zeta := fun z => d * (z - z₀) * V z
  have hratio : AnalyticAt ℂ ratio z₀ := analyticAt_const.mul hV
  have hzeta : AnalyticAt ℂ zeta z₀ :=
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul hV
  have hzeta0 : zeta z₀ = 0 := by simp [zeta]
  have hratio0 : ratio z₀ = d := by simp [ratio, hV0]
  have hderiv (z : ℂ) (hVz : AnalyticAt ℂ V z) :
      deriv zeta z = d * (V z + (z - z₀) * deriv V z) := by
    have h := (((hasDerivAt_id z).sub_const z₀).mul
      hVz.differentiableAt.hasDerivAt).const_mul d
    simpa only [zeta, Pi.mul_apply, id_eq, one_mul, mul_assoc] using h.deriv
  have hd0 : deriv zeta z₀ = d := by
    rw [hderiv z₀ hV]
    simp only [hV0, sub_self, zero_mul, add_zero, mul_one]
  have hzetane : deriv zeta z₀ ≠ 0 := by rw [hd0]; exact hdne
  let X := hzeta.hasStrictDerivAt.localInverse zeta (deriv zeta z₀) z₀ hzetane
  have hX : AnalyticAt ℂ X 0 := by
    simpa only [hzeta0] using hzeta.analyticAt_localInverse hzetane
  have hX0 : X 0 = z₀ := by
    have ht :=
      (hzeta.hasStrictDerivAt.hasStrictFDerivAt_equiv hzetane).localInverse_apply_image
    simpa only [hzeta0] using ht
  refine ⟨zeta, X, ratio, hzeta, hX, hratio, hzeta0, hd0, hratio0, hX0, ?_, ?_, ?_, ?_⟩
  · filter_upwards [] with z
    dsimp only [ratio, zeta]
    ring
  · have hJslit : ∀ᶠ z in 𝓝 z₀, J z ∈ slitPlane :=
      hJ.continuousAt.eventually (hJ0 ▸ isOpen_slitPlane.mem_nhds one_mem_slitPlane)
    filter_upwards [hJslit.filter_mono nhdsWithin_le_nhds,
      hJ.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hV.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hEuler.filter_mono nhdsWithin_le_nhds, hgsq.filter_mono nhdsWithin_le_nhds]
      with z hJz hJa hVa he hg2
    have hjne : J z ≠ 0 := slitPlane_ne_zero hJz
    have hvne : V z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hjne)
    have hdV : deriv V z = (2 / q) * J z ^ (2 / q - 1) * deriv J z :=
      (hJa.differentiableAt.hasDerivAt.cpow_const hJz).deriv
    have hp : J z * J z ^ (2 / q - 1) = V z := by
      calc
        J z * J z ^ (2 / q - 1) = J z ^ (1 : ℂ) * J z ^ (2 / q - 1) := by
          rw [cpow_one]
        _ = J z ^ (1 + (2 / q - 1)) := (cpow_add _ _ hjne).symm
        _ = V z := by dsimp only [V]; congr 1; ring
    have hpol : q * J z * deriv V z = 2 * V z * deriv J z := by
      rw [hdV]
      calc
        q * J z * ((2 / q) * J z ^ (2 / q - 1) * deriv J z) =
            q * (2 / q) * (J z * J z ^ (2 / q - 1)) * deriv J z := by ring
        _ = 2 * V z * deriv J z := by rw [mul_div_cancel₀ 2 hq, hp]
    have he' : 2 * (z - z₀) * deriv J z + q * J z = q * g z := by
      dsimp only [q]
      linear_combination 2 * he
    have hlin : J z * (V z + (z - z₀) * deriv V z) = V z * g z := by
      apply mul_left_cancel₀ hq
      calc
        q * (J z * (V z + (z - z₀) * deriv V z)) =
            q * J z * V z + (z - z₀) * (q * J z * deriv V z) := by ring
        _ = V z * (2 * (z - z₀) * deriv J z + q * J z) := by rw [hpol]; ring
        _ = q * (V z * g z) := by rw [he']; ring
    have hnorm : V z ^ m * (V z + (z - z₀) * deriv V z) ^ 2 = g z ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hjne)
      calc
        J z ^ 2 * (V z ^ m * (V z + (z - z₀) * deriv V z) ^ 2) =
            V z ^ m * (J z * (V z + (z - z₀) * deriv V z)) ^ 2 := by ring
        _ = V z ^ m * (V z * g z) ^ 2 := by rw [hlin]
        _ = V z ^ (m + 2) * g z ^ 2 := by rw [zpow_add₀ hvne]; simp only [zpow_ofNat]; ring
        _ = J z ^ 2 * g z ^ 2 := by rw [hVpow]
    rw [hderiv z hVa]
    dsimp only [zeta]
    rw [mul_zpow, mul_zpow]
    calc
      (d * (V z + (z - z₀) * deriv V z)) ^ 2 *
          (d ^ m * (z - z₀) ^ m * V z ^ m) =
          (d ^ m * d ^ 2) * (z - z₀) ^ m *
            (V z ^ m * (V z + (z - z₀) * deriv V z) ^ 2) := by ring
      _ = (z - z₀) ^ m * F z := by
        rw [← zpow_ofNat d 2, ← zpow_add₀ hdne, hd, hnorm, hg2]
        field_simp [hFzero]
  · have hr := hzeta.hasStrictDerivAt.eventually_right_inverse hzetane
    rw [hzeta0] at hr
    exact hr
  · exact hzeta.hasStrictDerivAt.eventually_left_inverse hzetane


/-- At a zero or simple pole the coordinate has an analytic nonzero removable
ratio and an analytic inverse. The normalization fixes its derivative branch.
Olver, Chapter 12, (14.08)–(14.13), p. 476, in the nonresonant range `m>=-1`. -/
theorem exists_analytic_power_liouville_coordinate {F : ℂ → ℂ} {z₀ d : ℂ} {m : ℤ}
    (hm : -1 ≤ m) (hF : AnalyticAt ℂ F z₀) (hFzero : F z₀ ≠ 0)
    (hd : d ^ (m + 2) = F z₀) :
    ∃ zeta X ratio : ℂ → ℂ,
      AnalyticAt ℂ zeta z₀ ∧ AnalyticAt ℂ X 0 ∧ AnalyticAt ℂ ratio z₀ ∧
      zeta z₀ = 0 ∧ deriv zeta z₀ = d ∧ ratio z₀ = d ∧ X 0 = z₀ ∧
      (fun z => zeta z) =ᶠ[𝓝 z₀] (fun z => (z - z₀) * ratio z) ∧
      (fun z => deriv zeta z ^ 2 * zeta z ^ m) =ᶠ[𝓝[≠] z₀]
        (fun z => (z - z₀) ^ m * F z) ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun z => X (zeta z)) =ᶠ[𝓝 z₀] id := by
  have hα : -1 < (m : ℝ) / 2 := by
    have hr : (-1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨g, J, _, hJ, _, hJ0, hgsq, hEuler⟩ :=
    exists_analytic_normalized_euler_primitive hF hFzero hα
  have hc : (((m : ℝ) / 2 + 1 : ℝ) : ℂ) = ((m : ℂ) + 2) / 2 := by push_cast; ring
  exact exists_analytic_power_liouville_coordinate_of_euler_primitive
    (by omega) hFzero hd hJ hJ0 hgsq
    (by simpa only [hc] using hEuler)

-- Retain the original analyticity hypothesis on the potential.
set_option linter.unusedVariables false in
set_option maxHeartbeats 800000 in
/-- The same analytic coordinate exists at higher poles when every resonant
square-root Laurent residue vanishes. For odd pole order the condition is empty;
for `m=-2*k-2` it is exactly the vanishing of the coefficient of order `k` of
the analytic square root `R`. Without this condition an unavoidable logarithm
can prevent analytic normalization. Olver, Chapter 12, §14, p. 476, with its
higher-pole residue qualification made explicit. -/
theorem exists_analytic_power_liouville_coordinate_of_zero_residue
    {F R : ℂ → ℂ} {z₀ d : ℂ} {m : ℤ}
    (hm : m < -2) (hF : AnalyticAt ℂ F z₀) (hR : AnalyticAt ℂ R z₀)
    (hFzero : F z₀ ≠ 0) (hroot : (fun z => R z ^ 2) =ᶠ[𝓝 z₀] F)
    (hd : d ^ (m + 2) = F z₀)
    (hresidue : ∀ n : ℕ, (m : ℂ) + 2 + 2 * n = 0 → iteratedDeriv n R z₀ = 0) :
    ∃ zeta X ratio : ℂ → ℂ,
      AnalyticAt ℂ zeta z₀ ∧ AnalyticAt ℂ X 0 ∧ AnalyticAt ℂ ratio z₀ ∧
      zeta z₀ = 0 ∧ deriv zeta z₀ = d ∧ ratio z₀ = d ∧ X 0 = z₀ ∧
      (fun z => zeta z) =ᶠ[𝓝 z₀] (fun z => (z - z₀) * ratio z) ∧
      (fun z => deriv zeta z ^ 2 * zeta z ^ m) =ᶠ[𝓝[≠] z₀]
        (fun z => (z - z₀) ^ m * F z) ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun z => X (zeta z)) =ᶠ[𝓝 z₀] id := by
  have hmq : m + 2 ≠ 0 := by omega
  have hroot0 : R z₀ ^ 2 = F z₀ := hroot.eq_of_nhds
  have hR0 : R z₀ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hroot0
    exact hFzero hroot0.symm
  let c : ℝ := ((m : ℝ) + 2) / 2
  let C : ℂ := c
  let f := fun t : ℂ => (C / R z₀) * R (t + z₀)
  let g := fun z => R z / R z₀
  have hc : C = ((m : ℂ) + 2) / 2 := by dsimp only [C, c]; push_cast; ring
  have hf : AnalyticAt ℂ f 0 := by
    exact analyticAt_const.fun_mul (hR.comp_of_eq (analyticAt_id.fun_add analyticAt_const)
      (zero_add z₀))
  have hvalue : (c : ℂ) * (1 : ℂ) = f 0 := by
    dsimp only [f, C]
    rw [zero_add, div_mul_cancel₀ _ hR0, mul_one]
  have hres (n : ℕ) (_ : 0 < n) (he : (c : ℂ) + n = 0) :
      iteratedDeriv n f 0 = 0 := by
    have H : (m : ℂ) + 2 + 2 * n = 0 := by
      dsimp only [c] at he
      push_cast at he
      linear_combination 2 * he
    have hr := hresidue n H
    simp only [f, iteratedDeriv_const_mul_field, iteratedDeriv_comp_add_const,
      zero_add, hr, mul_zero]
  obtain ⟨K, hK, hK0, hKE⟩ := hf.exists_euler_primitive 1 hvalue hres
  let J := fun z => K (z - z₀)
  have hJ : AnalyticAt ℂ J z₀ := hK.comp_of_eq
    (analyticAt_id.fun_sub analyticAt_const) (sub_self z₀)
  have hJ0 : J z₀ = 1 := by simpa only [J, sub_self] using hK0
  have hgsq : (fun z => g z ^ 2) =ᶠ[𝓝 z₀] (fun z => F z / F z₀) := by
    filter_upwards [hroot] with z hz
    dsimp only [g]
    rw [div_pow, hz, hroot0]
  have hEuler : (fun z => (z - z₀) * deriv J z + C * J z)
      =ᶠ[𝓝 z₀] (fun z => C * g z) := by
    have ht : Tendsto (fun z : ℂ => z - z₀) (𝓝 z₀) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ => z - z₀) z₀ := continuousAt_id.sub_const z₀
      simpa only [sub_self] using hc.tendsto
    filter_upwards [hKE.comp_tendsto ht, ht.eventually hK.eventually_analyticAt]
      with z he hKa
    have hJd : deriv J z = deriv K (z - z₀) := by
      have hd := hKa.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).sub_const z₀)
      simpa only [J, Function.comp_def, id_eq, mul_one] using hd.deriv
    rw [hJd]
    calc
      _ = f (z - z₀) := he
      _ = C * g z := by dsimp only [f, g]; rw [sub_add_cancel]; ring
  exact exists_analytic_power_liouville_coordinate_of_euler_primitive hmq hFzero hd hJ hJ0 hgsq
    (by simpa only [hc] using hEuler)

/-- Exact compound comparison identity, before coefficient extraction. It
makes every divisibility condition at the transition point explicit through
`Q'` and the two residual coefficients. Olver, Chapter 12, §14, p. 477. -/
theorem compound_comparison_residual {P Q A B ψ : ℂ → ℂ} {z : ℂ}
    (hP : AnalyticAt ℂ P z) (hQ : AnalyticAt ℂ Q z)
    (hA : AnalyticAt ℂ A z) (hB : AnalyticAt ℂ B z)
    (heq : (fun t => deriv (deriv P) t) =ᶠ[𝓝 z] (fun t => Q t * P t)) :
    let W := fun t => P t * A t + deriv P t * B t
    deriv (deriv W) z - (Q z + ψ z) * W z =
      P z * (deriv (deriv A) z + 2 * Q z * deriv B z + deriv Q z * B z - ψ z * A z) +
        deriv P z * (2 * deriv A z + deriv (deriv B) z - ψ z * B z) := by
  have hsum := iteratedDeriv_fun_add (n := 2) (hP.mul hA).contDiffAt
    (hP.deriv.mul hB).contDiffAt
  have hPA := iteratedDeriv_fun_mul (n := 2) hP.contDiffAt hA.contDiffAt
  have hPB := iteratedDeriv_fun_mul (n := 2) hP.deriv.contDiffAt hB.contDiffAt
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_succ] at hsum hPA hPB
  simp only [Pi.mul_def] at hsum
  have hsecond : deriv (deriv P) z = Q z * P z := heq.eq_of_nhds
  have hthird : deriv (deriv (deriv P)) z = deriv Q z * P z + Q z * deriv P z :=
    heq.deriv_eq.trans (hQ.differentiableAt.hasDerivAt.mul hP.differentiableAt.hasDerivAt).deriv
  dsimp only
  rw [hsum, hPA, hPB, hthird, hsecond]
  ring

/-- The power Liouville transformation turns the generic analytic higher-zero
family into a simple-pole comparison equation. All powers are integer, so no
new branch of the independent variable is needed in this identity.
Olver, Chapter 12, (14.17)–(14.19), pp. 477–478. -/
theorem power_liouville_simplePole_residual {ψ W : ℂ → ℂ} {z u c : ℂ} (m : ℕ)
    (hz : z ≠ 0) (hW : AnalyticAt ℂ W (z ^ (m + 2))) :
    let η := fun t : ℂ => t ^ (m + 2)
    let a := fun t : ℂ => exp (-((m + 1 : ℕ) : ℂ) / 2 * log t) /
      ((m + 2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)
    let w := fun t => a t * W (η t)
    z ∈ slitPlane →
      deriv (deriv w) z -
        (u ^ 2 * z ^ m + c / z ^ 2 + z ^ m * ψ (η z)) * w z =
      a z * deriv η z ^ 2 *
        (deriv (deriv W) (η z) -
          (u ^ 2 / (((m + 2 : ℕ) : ℂ) ^ 2 * η z) +
            (c - ((m + 1 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) / 4) /
              (((m + 2 : ℕ) : ℂ) ^ 2 * η z ^ 2) +
            ψ (η z) / (((m + 2 : ℕ) : ℂ) ^ 2 * η z)) * W (η z)) := by
  intro η a w hslit
  let k : ℂ := -((m + 1 : ℕ) : ℂ) / 2
  let q : ℂ := ((m + 2 : ℕ) : ℂ)
  have ha : AnalyticAt ℂ a z :=
    ((analyticAt_const.mul (analyticAt_clog hslit)).cexp).div_const
  have hη : AnalyticAt ℂ η z := analyticAt_id.pow _
  have haderiv : ∀ t ∈ slitPlane, deriv a t = k / t * a t := by
    intro t ht
    have hd := (((hasDerivAt_log ht).const_mul k).cexp).div_const
      (((m + 2 : ℕ) : ℂ) ^ (1 / 2 : ℂ))
    convert hd.deriv using 1
    dsimp only [a, k]
    ring
  have had : deriv a z = k / z * a z := haderiv z hslit
  have hadd : deriv (deriv a) z = k * (k - 1) / z ^ 2 * a z := by
    have he : deriv a =ᶠ[𝓝 z] fun t => k / t * a t :=
      (isOpen_slitPlane.eventually_mem hslit).mono fun t ht => haderiv t ht
    rw [he.deriv_eq]
    have hd := ((hasDerivAt_const z k).div (hasDerivAt_id z) hz).mul
      ha.differentiableAt.hasDerivAt
    simp only [Pi.mul_def, Pi.div_def, id_eq] at hd
    rw [hd.deriv, had]
    field_simp
    ring
  have hηd : deriv η z = q * z ^ (m + 1) := by
    simpa only [η, q, show m + 2 - 1 = m + 1 by omega] using (hasDerivAt_pow (m + 2) z).deriv
  have hηdd : deriv (deriv η) z = q * ((m + 1 : ℕ) : ℂ) * z ^ m := by
    have he : deriv η = fun t => q * t ^ (m + 1) := by
      funext t
      simpa only [η, q, show m + 2 - 1 = m + 1 by omega] using (hasDerivAt_pow (m + 2) t).deriv
    rw [he]
    simpa only [show m + 1 - 1 = m by omega, mul_assoc] using
      ((hasDerivAt_pow (m + 1) z).const_mul q).deriv
  have hsecond := deriv_deriv_smul_scomp ha.contDiffAt hη.contDiffAt hW.contDiffAt
  simp only [smul_eq_mul] at hsecond
  dsimp only [w]
  rw [hsecond, had, hadd, hηd, hηdd]
  dsimp only [η, q, k]
  push_cast
  have hqcast : (m : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (by omega : m + 2 ≠ 0)
  field_simp [hz, hqcast]
  ring

end Complex
