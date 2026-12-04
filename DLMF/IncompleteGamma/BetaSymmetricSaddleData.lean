/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaSymmetricCoordinates
public import DLMFMathlib.Analysis.Analytic.QuadraticInverse
import DLMFMathlib.Analysis.Complex.LocallyUniformLogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Analytic coordinates of the symmetric beta saddle

Temme, *Special Functions* (1996), Chapter 11, equations (11.45)–(11.46),
pages 292–294. The entropy derivatives identify the normalized analytic saddle
map and the pole-subtracted amplitude defines the Taylor coefficient algorithm.
The amplitude at the center uses the removable germ of a logarithmic derivative.
-/

public noncomputable section

open Complex Filter
open scoped Real Topology

namespace DLMF.Statistical

/-- The entropy phase normalized to vanish at the beta saddle.
Temme (11.45). -/
@[expose]
def betaSymmetricPhase (s : ℝ) (t : ℂ) : ℂ :=
  -(s : ℂ) * log (t / s) - (1 - s : ℂ) * log ((1 - t) / (1 - s))

/-- The inverse branch with `t'(0)=i√(s(1-s))`.
Temme (11.45). -/
@[expose]
def betaSymmetricSaddleInverse (s : ℝ) : ℂ → ℂ :=
  quadraticInverse (betaSymmetricPhase s) s (I * _root_.Real.sqrt (s * (1 - s)))

/-- The pole-subtracted beta amplitude, filled at its removable pole.
Temme (11.45)–(11.46). -/
@[expose]
def betaSymmetricSaddleAmplitude (s x : ℝ) (u : ℂ) : ℂ :=
  let η := Real.betaEta s x
  let raw := fun v : ℂ => deriv (betaSymmetricSaddleInverse s) v /
    (betaSymmetricSaddleInverse s v - x) - (v + I * η)⁻¹
  if u = -I * η then limUnder (𝓝[≠] u) raw else raw u

/-- The explicit derivative algorithm for the symmetric beta coefficients.
Temme (11.46). -/
@[expose]
def betaSymmetricSaddleCoefficient (n : ℕ) (s x : ℝ) : ℂ :=
  -I * ((2 * n - 1).doubleFactorial : ℂ) *
    iteratedDeriv (2 * n) (betaSymmetricSaddleAmplitude s x) 0 / (2 * n).factorial

/-- The defining entropy phase. -/
theorem betaSymmetricPhase_def (s : ℝ) (t : ℂ) :
    betaSymmetricPhase s t =
      -(s : ℂ) * log (t / s) - (1 - s : ℂ) * log ((1 - t) / (1 - s)) := rfl

/-- The defining normalized quadratic inverse. -/
theorem betaSymmetricSaddleInverse_def (s : ℝ) :
    betaSymmetricSaddleInverse s =
      quadraticInverse (betaSymmetricPhase s) s (I * _root_.Real.sqrt (s * (1 - s))) := rfl

/-- The defining pole-subtracted amplitude. -/
theorem betaSymmetricSaddleAmplitude_def (s x : ℝ) (u : ℂ) :
    betaSymmetricSaddleAmplitude s x u =
      let η := Real.betaEta s x
      let raw := fun v : ℂ => deriv (betaSymmetricSaddleInverse s) v /
        (betaSymmetricSaddleInverse s v - x) - (v + I * η)⁻¹
      if u = -I * η then limUnder (𝓝[≠] u) raw else raw u := rfl

/-- The defining Taylor-derivative coefficient. -/
theorem betaSymmetricSaddleCoefficient_def (n : ℕ) (s x : ℝ) :
    betaSymmetricSaddleCoefficient n s x =
      -I * ((2 * n - 1).doubleFactorial : ℂ) *
        iteratedDeriv (2 * n) (betaSymmetricSaddleAmplitude s x) 0 /
          (2 * n).factorial := rfl

/-- The entropy phase has its rational logarithmic derivative off the two cuts. -/
theorem hasDerivAt_betaSymmetricPhase {s : ℝ} {w : ℂ}
    (hs : s ≠ 0) (hs1 : s ≠ 1)
    (hw : w / s ∈ slitPlane) (hw1 : (1 - w) / (1 - s) ∈ slitPlane) :
    HasDerivAt (betaSymmetricPhase s) ((w - s) / (w * (1 - w))) w := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hs10 : (1 - s : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs1.symm
  have hw0 : w ≠ 0 := (div_ne_zero_iff.mp (slitPlane_ne_zero hw)).1
  have hw10 : 1 - w ≠ 0 := (div_ne_zero_iff.mp (slitPlane_ne_zero hw1)).1
  have h1 := ((hasDerivAt_id w).div_const (s : ℂ)).clog hw
  have h2 := (((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).div_const
    (1 - s : ℂ)).clog hw1
  have hd := (h1.const_mul (-(s : ℂ))).sub (h2.const_mul (1 - s : ℂ))
  simp only [Pi.sub_def, id_eq] at hd
  have he : (w - s) / (w * (1 - w)) =
      -(s : ℂ) * (1 / s / (w / s)) -
        (1 - s : ℂ) * ((0 - 1) / (1 - s) / ((1 - w) / (1 - s))) := by
    field_simp [hs0, hs10, hw0, hw10]
    ring
  rw [he]
  exact hd
/-- The entropy phase is holomorphic near its interior real saddle. -/
theorem analyticAt_betaSymmetricPhase {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    AnalyticAt ℂ (betaSymmetricPhase s) s := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hs10 : (1 - s : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs1.ne'
  have h1 : AnalyticAt ℂ (fun z : ℂ => log (z / s)) s := by
    apply (analyticAt_id.div_const).clog
    simpa only [id_eq, div_self hs0] using one_mem_slitPlane
  have h2 : AnalyticAt ℂ (fun z : ℂ => log ((1 - z) / (1 - s))) s := by
    apply ((analyticAt_const.sub analyticAt_id).div_const).clog
    simpa only [Pi.sub_apply, id_eq, div_self hs10] using one_mem_slitPlane
  exact (analyticAt_const.mul h1).sub (analyticAt_const.mul h2)

/-- The first two derivatives of the entropy phase at its saddle. -/
theorem betaSymmetricPhase_derivatives {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    deriv (betaSymmetricPhase s) s = 0 ∧
      iteratedDeriv 2 (betaSymmetricPhase s) s = 1 / ((s : ℂ) * (1 - s)) := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hs10 : (1 - s : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs1.ne'
  have hw : (s : ℂ) / s ∈ slitPlane := by rw [div_self hs0]; exact one_mem_slitPlane
  have hw1 : (1 - s : ℂ) / (1 - s) ∈ slitPlane := by
    rw [div_self hs10]; exact one_mem_slitPlane
  have hd := hasDerivAt_betaSymmetricPhase hs.ne' hs1.ne hw hw1
  refine ⟨by simpa only [sub_self, zero_div] using hd.deriv, ?_⟩
  have he : deriv (betaSymmetricPhase s) =ᶠ[𝓝 (s : ℂ)]
      (fun z => (z - s) / (z * (1 - z))) := by
    have harg1 : ContinuousAt (fun z : ℂ => z / s) s := by fun_prop
    have harg2 : ContinuousAt (fun z : ℂ => (1 - z) / (1 - s)) s := by fun_prop
    filter_upwards [harg1.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hw),
      harg2.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hw1)] with z h₁ h₂
    exact (hasDerivAt_betaSymmetricPhase hs.ne' hs1.ne h₁ h₂).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have hr := ((hasDerivAt_id (s : ℂ)).sub_const (s : ℂ)).div
    ((hasDerivAt_id (s : ℂ)).mul
      ((hasDerivAt_const (s : ℂ) (1 : ℂ)).sub (hasDerivAt_id (s : ℂ))))
    (mul_ne_zero hs0 hs10)
  simp only [Pi.div_def, Pi.mul_def, Pi.sub_def, id_eq] at hr
  rw [hr.deriv]
  field_simp [hs0, hs10]
  ring
/-- The inverse germ satisfies the precise phase equation and imaginary normalization.
Temme (11.45). -/
theorem betaSymmetricSaddleInverse_spec {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    IsAnalyticSaddleMap (betaSymmetricPhase s) (fun u => -u ^ 2 / 2) 0 s
      (I * _root_.Real.sqrt (s * (1 - s))) (betaSymmetricSaddleInverse s) := by
  have hds := betaSymmetricPhase_derivatives hs hs1
  have hsr : 0 < s * (1 - s) := mul_pos hs (sub_pos.mpr hs1)
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hs10 : (1 - s : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs1.ne'
  have hd : I * (Real.sqrt (s * (1 - s)) : ℂ) ≠ 0 :=
    mul_ne_zero I_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hsr).ne')
  have hG : AnalyticAt ℂ (fun u : ℂ => -u ^ 2 / 2) 0 := by fun_prop
  have hG' : deriv (fun u : ℂ => -u ^ 2 / 2) 0 = 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).pow 2).neg.div_const 2).deriv
    norm_num only [id_eq, pow_one, Nat.cast_ofNat, mul_zero, neg_zero, zero_div] at h
    simpa only [Pi.neg_def, Pi.pow_def, id_eq] using h
  have hG'' : iteratedDeriv 2 (fun u : ℂ => -u ^ 2 / 2) 0 = -1 := by
    have he : (fun u : ℂ => -u ^ 2 / 2) = fun u => (-1 / 2 : ℂ) * u ^ 2 := by
      funext u; ring
    rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    norm_num
  rw [betaSymmetricSaddleInverse_def, quadraticInverse_def]
  apply Complex.analyticSaddleMap_spec
    (analyticAt_betaSymmetricPhase hs hs1) hG hds.1 hG'
    (by rw [hds.2]; exact one_div_ne_zero (mul_ne_zero hs0 hs10)) hd
  rw [hds.2, hG'', mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hsr.le]
  push_cast
  field_simp

/-- Pole subtraction is analytic, including at the central beta transition.
Temme (11.45)–(11.46). -/
theorem analyticAt_betaSymmetricSaddleAmplitude {s x : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hx : 0 < x) (hx1 : x < 1) :
    AnalyticAt ℂ (betaSymmetricSaddleAmplitude s x) 0 := by
  have hg := betaSymmetricSaddleInverse_spec hs hs1
  by_cases hxs : x = s
  · subst x
    have hη : Real.betaEta s s = 0 := by
      simp [Real.betaEta, div_self hs.ne', div_self (sub_pos.mpr hs1).ne']
    let f : ℂ → ℂ := fun u => betaSymmetricSaddleInverse s u - (s : ℂ)
    have hf : AnalyticAt ℂ f 0 := hg.analyticAt.sub analyticAt_const
    have hf0 : f 0 = 0 := by dsimp only [f]; rw [hg.value, sub_self]
    have hfd : deriv f 0 ≠ 0 := by
      dsimp only [f]
      rw [deriv_sub_const, hg.derivative]
      exact mul_ne_zero I_ne_zero
        (by exact_mod_cast (Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr hs1))).ne')
    have hord : meromorphicOrderAt f 0 = (1 : WithTop ℤ) := by
      rw [hf.meromorphicOrderAt_eq,
        hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf0 hfd]
      simp
    have ha := hf.meromorphicAt.analyticAt_logDeriv_sub_principalPart_filled hord
    have he : betaSymmetricSaddleAmplitude s s = fun z => if z = 0 then
        limUnder (𝓝[≠] (0 : ℂ)) (fun w => deriv (betaSymmetricSaddleInverse s) w /
          (betaSymmetricSaddleInverse s w - (s : ℂ)) - w⁻¹)
      else deriv (betaSymmetricSaddleInverse s) z /
        (betaSymmetricSaddleInverse s z - (s : ℂ)) - z⁻¹ := by
      funext z
      rw [betaSymmetricSaddleAmplitude_def]
      simp only [hη, ofReal_zero, mul_zero, add_zero]
      split_ifs with hz
      · rw [hz]
      · rfl
    rw [he]
    simpa only [sub_zero, Int.cast_one, one_mul, logDeriv_apply, f, deriv_sub_const] using ha
  · have hη : Real.betaEta s x ≠ 0 := by
      intro he
      have hpos := (Real.betaEta_equation hs hs1 hx hx1).2 hxs
      rw [he, zero_div] at hpos
      exact lt_irrefl 0 hpos
    have hden : betaSymmetricSaddleInverse s 0 - (x : ℂ) ≠ 0 := by
      rw [hg.value]
      exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hxs)
    have hp : (0 : ℂ) + I * Real.betaEta s x ≠ 0 := by
      rw [zero_add]
      exact mul_ne_zero I_ne_zero (by exact_mod_cast hη)
    have ha := (hg.analyticAt.deriv.div (hg.analyticAt.sub analyticAt_const) hden).sub
      ((analyticAt_id.add analyticAt_const).inv hp)
    apply ha.congr
    have hpole : (0 : ℂ) ≠ -I * Real.betaEta s x :=
      Ne.symm (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (by exact_mod_cast hη))
    filter_upwards [eventually_ne_nhds hpole] with u hu
    simp only [betaSymmetricSaddleAmplitude_def, hu, ↓reduceIte,
      Pi.div_apply, Pi.sub_apply, Pi.inv_apply, Pi.add_apply, id_eq]

/-- The entropy phase vanishes at the saddle. -/
theorem betaSymmetricPhase_self {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    betaSymmetricPhase s s = 0 := by
  have h0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have h1 : (1 - (s : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hs1).ne'
  simp [betaSymmetricPhase_def, h0, h1]

/-- On the interior real interval, the entropy phase is half the squared transition variable. -/
theorem betaSymmetricPhase_ofReal {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    betaSymmetricPhase s x = ((Real.betaEta s x ^ 2 / 2 : ℝ) : ℂ) := by
  have ha := Complex.ofReal_log (div_pos hx hs).le
  have hb := Complex.ofReal_log (div_pos (sub_pos.mpr hx1) (sub_pos.mpr hs1)).le
  push_cast at ha hb
  rw [betaSymmetricPhase_def, ← ha, ← hb]
  have he : -s * Real.log (x / s) - (1 - s) * Real.log ((1 - x) / (1 - s)) =
      Real.betaEta s x ^ 2 / 2 := by
    linear_combination (Real.betaEta_equation hs hs1 hx hx1).1
  exact_mod_cast he

end DLMF.Statistical
