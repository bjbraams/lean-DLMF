/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.MarcumFixedOrder
public import DLMFMathlib.Analysis.Analytic.QuadraticInverse
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import DLMF.Bessel.Basic.SecondKind
import DLMFMathlib.Analysis.Complex.IteratedDeriv
import DLMFMathlib.Analysis.Complex.LocallyUniformLogDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Marcum function uniformly in the order (Temme §11.4)

The saddle-point expansion of `Q_μ(x,y)` that is uniform in `μ ≥ 0`, Temme, *Special
Functions* (1996), Chapter 11, equations (11.81)–(11.83), pages 303–305. With
`ξ = 2√(xy)`, `ρ = √(y/x)` and `β = μ/ξ`, the phase `a(t) = (t + t⁻¹)/2 - β log t` has the
positive saddle `t₀ = e^γ`, `γ = arsinh β`. The saddle inverse is the analytic germ `t(u)` with
`a(t(u)) - a(t₀) = -u²/2` and `t'(0) = i e^γ/√(cosh γ)`; the pole `t = ρ` of the integrand maps
to `u = i u₀`, where `u₀` is the signed pole coordinate. The pole-subtracted amplitude is given
its removable value at that point, so the coefficients `c_n` are Taylor coefficients also on
the transition line `y = x + μ`, where `u₀ = 0`.

## Main definitions

* `marcumSaddlePhase`, `marcumSaddleInverse`: the phase `a(t)` and the saddle inverse `t(u)`.
* `Real.marcumPoleCoordinate`: the signed pole coordinate `u₀`.
* `marcumSaddleAmplitude`, `marcumSaddleCoefficient`: the pole-subtracted amplitude and its
  Taylor coefficients `c_n = f⁽ⁿ⁾(0)/(i n!)`.
* `Real.marcumQZeroOrder`: the order-zero value `Q₁(x,y) - e^{-x-y} I₀(2√(xy))`.

## Main results

* `marcumSaddleInverse_spec'`, `marcumSaddleInverse_spec`: the saddle inverse is an analytic
  saddle map.
* `Real.marcumPoleCoordinate_sq'`, `Real.marcumPoleCoordinate_sq`: `u₀²/2` in closed form.
* `analyticAt_marcumSaddleAmplitude`, `im_marcumSaddleCoefficient_even`: analyticity of the
  amplitude and reality of the even coefficients.
* `Real.tendsto_marcumQ_zero_order`: `Q_μ → Q₀` as `μ → 0⁺`.
* `Real.marcumPoleCoordinate_eq_zero_iff`: `u₀ = 0` exactly on `y = x + μ`.
* `exists_marcumQ_variable_order_uniform_remainder`: the expansion (11.83) with a remainder
  bound uniform in `μ ≥ 0` and in `ρ` on compact subsets of `(0, ∞)`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Finset
open scoped ComplexConjugate Real Topology

namespace DLMF.Statistical

/-- The phase `a(t) = (t + t⁻¹)/2 - β log t` of the Marcum saddle-point integral, with the
principal logarithm (Temme (11.81)). -/
@[expose]
def marcumSaddlePhase (β : ℝ) (t : ℂ) : ℂ := (t + t⁻¹) / 2 - β * log t

/-- The saddle inverse `t(u)`: the analytic germ at `u = 0` with `t(0) = e^γ`, `γ = arsinh β`,
`t'(0) = i e^γ/√(cosh γ)` and `a(t(u)) - a(e^γ) = -u²/2` (Temme (11.81)–(11.82)), given by
`quadraticInverse`. -/
@[expose]
def marcumSaddleInverse (β : ℝ) : ℂ → ℂ :=
  let γ := _root_.Real.arsinh β
  quadraticInverse (marcumSaddlePhase β) (_root_.Real.exp γ)
    (I * _root_.Real.exp γ / _root_.Real.sqrt (_root_.Real.cosh γ))

/-- The signed pole coordinate
`u₀ = sign(γ - θ) √(2 (cosh θ - cosh γ + (γ - θ) sinh γ))` with `γ = arsinh β`, `θ = log ρ`:
the pole `t = ρ` corresponds to `u = i u₀` (Temme (11.82)). -/
@[expose]
def Real.marcumPoleCoordinate (β ρ : ℝ) : ℝ :=
  let γ := _root_.Real.arsinh β
  let θ := _root_.Real.log ρ
  SignType.sign (γ - θ) * _root_.Real.sqrt
    (2 * (_root_.Real.cosh θ - _root_.Real.cosh γ + (γ - θ) * _root_.Real.sinh γ))

/-- The pole-subtracted amplitude `f(u) = t'(u)/(ρ - t(u)) + 1/(u - i u₀)`, given at
`u = i u₀` the limit along the punctured neighbourhood (Temme (11.82)–(11.83)). -/
@[expose]
def marcumSaddleAmplitude (β ρ : ℝ) (u : ℂ) : ℂ :=
  let raw := fun v : ℂ => deriv (marcumSaddleInverse β) v / (ρ - marcumSaddleInverse β v) +
    (v - I * Real.marcumPoleCoordinate β ρ)⁻¹
  if u = I * Real.marcumPoleCoordinate β ρ then limUnder (𝓝[≠] u) raw else raw u

/-- The coefficient `c_n = f⁽ⁿ⁾(0)/(i n!)` of the pole-subtracted amplitude in the uniform
expansion (Temme (11.83)). -/
@[expose]
def marcumSaddleCoefficient (n : ℕ) (β ρ : ℝ) : ℂ :=
  iteratedDeriv n (marcumSaddleAmplitude β ρ) 0 / (I * n.factorial)

/-- The order-zero Marcum value `Q₀(x,y) = Q₁(x,y) - e^{-x-y} I₀(2√(xy))`, obtained from the
recurrence (11.64) at `μ = 0`. It is the limit of `Q_μ` as `μ → 0⁺`, while the Poisson
mixture `marcumQ 0 x y` uses the totalized value `P(0, y)` of TauCeti (Temme, after (11.83)). -/
@[expose]
def Real.marcumQZeroOrder (x y : ℝ) : ℝ :=
  marcumQ 1 x y - _root_.Real.exp (-x - y) *
    (DLMF.Bessel.besselI 0 (2 * _root_.Real.sqrt (x * y))).re

/-- The defining formula of the saddle phase. -/
theorem marcumSaddlePhase_def (β : ℝ) (t : ℂ) :
    marcumSaddlePhase β t = (t + t⁻¹) / 2 - β * log t := rfl

/-- The defining formula of the saddle inverse. -/
theorem marcumSaddleInverse_def (β : ℝ) :
    marcumSaddleInverse β =
      quadraticInverse (marcumSaddlePhase β) (_root_.Real.exp (_root_.Real.arsinh β))
        (I * _root_.Real.exp (_root_.Real.arsinh β) /
          _root_.Real.sqrt (_root_.Real.cosh (_root_.Real.arsinh β))) := rfl

/-- The defining formula of the signed pole coordinate. -/
theorem Real.marcumPoleCoordinate_def (β ρ : ℝ) :
    Real.marcumPoleCoordinate β ρ =
      SignType.sign (_root_.Real.arsinh β - _root_.Real.log ρ) * _root_.Real.sqrt
        (2 * (_root_.Real.cosh (_root_.Real.log ρ) -
          _root_.Real.cosh (_root_.Real.arsinh β) +
          (_root_.Real.arsinh β - _root_.Real.log ρ) *
            _root_.Real.sinh (_root_.Real.arsinh β))) := rfl

/-- The defining formula of the pole-subtracted amplitude. -/
theorem marcumSaddleAmplitude_def (β ρ : ℝ) (u : ℂ) :
    marcumSaddleAmplitude β ρ u =
      let raw := fun v : ℂ =>
        deriv (marcumSaddleInverse β) v / (ρ - marcumSaddleInverse β v) +
          (v - I * Real.marcumPoleCoordinate β ρ)⁻¹
      if u = I * Real.marcumPoleCoordinate β ρ then limUnder (𝓝[≠] u) raw else raw u := rfl

/-- The defining formula of the saddle coefficients. -/
theorem marcumSaddleCoefficient_def (n : ℕ) (β ρ : ℝ) :
    marcumSaddleCoefficient n β ρ =
      iteratedDeriv n (marcumSaddleAmplitude β ρ) 0 / (I * n.factorial) := rfl

/-- The defining formula of the order-zero Marcum value. -/
theorem Real.marcumQZeroOrder_def (x y : ℝ) :
    Real.marcumQZeroOrder x y = marcumQ 1 x y - _root_.Real.exp (-x - y) *
      (DLMF.Bessel.besselI 0 (2 * _root_.Real.sqrt (x * y))).re := rfl

/-- Analyticity of the saddle phase away from its cut. -/
private theorem analyticAt_marcumSaddlePhase {β : ℝ} {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (marcumSaddlePhase β) z := by
  have ha : AnalyticAt ℂ (fun w : ℂ => (w + w⁻¹) / 2) z :=
    (analyticAt_id.add (analyticAt_id.inv (slitPlane_ne_zero hz))).div_const (c := (2 : ℂ))
  have hb : AnalyticAt ℂ (fun w : ℂ => log w) z := analyticAt_clog hz
  exact ha.sub (analyticAt_const.mul hb)

/-- Complex derivative of the saddle phase. -/
private theorem hasDerivAt_marcumSaddlePhase {β : ℝ} {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (marcumSaddlePhase β) (((z - z⁻¹) / 2 - (β : ℂ)) / z) z := by
  have hn := slitPlane_ne_zero hz
  have h₁ := ((hasDerivAt_id z).add ((hasDerivAt_id z).inv hn)).div_const (2 : ℂ)
  have h₂ := ((hasDerivAt_id z).clog hz).const_mul (β : ℂ)
  have h := h₁.sub h₂
  refine (show HasDerivAt (marcumSaddlePhase β) _ z from h).congr_deriv ?_
  simp only [id_eq]
  field_simp [hn]
  ring

/-- Evaluate the derivatives of the phase at the saddle. -/
private theorem marcumSaddlePhase_derivatives (β : ℝ) :
    let γ := _root_.Real.arsinh β
    let r := _root_.Real.exp γ
    let c := _root_.Real.cosh γ
    deriv (marcumSaddlePhase β) (r : ℂ) = 0 ∧
      iteratedDeriv 2 (marcumSaddlePhase β) (r : ℂ) = (c : ℂ) / (r : ℂ) ^ 2 := by
  let γ := _root_.Real.arsinh β
  let r := _root_.Real.exp γ
  let c := _root_.Real.cosh γ
  have hr : 0 < r := _root_.Real.exp_pos _
  have hn : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hz : (r : ℂ) ∈ slitPlane := Or.inl (by simpa only [ofReal_re] using hr)
  have hbR : β = (r - r⁻¹) / 2 := by
    have H := _root_.Real.sinh_arsinh β
    rw [_root_.Real.sinh_eq, _root_.Real.exp_neg] at H
    exact H.symm
  have hcR : c = (r + r⁻¹) / 2 := by
    dsimp only [c, r]
    rw [_root_.Real.cosh_eq, _root_.Real.exp_neg]
  have hb := congrArg Complex.ofReal hbR
  have hc := congrArg Complex.ofReal hcR
  push_cast at hb hc
  change deriv (marcumSaddlePhase β) (r : ℂ) = 0 ∧
    iteratedDeriv 2 (marcumSaddlePhase β) (r : ℂ) = (c : ℂ) / (r : ℂ) ^ 2
  refine ⟨?_, ?_⟩
  · rw [(hasDerivAt_marcumSaddlePhase hz).deriv, hb, sub_self, zero_div]
  have he : deriv (marcumSaddlePhase β) =ᶠ[𝓝 (r : ℂ)]
      fun z => ((z - z⁻¹) / 2 - (β : ℂ)) / z := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with z hz'
    exact (hasDerivAt_marcumSaddlePhase hz').deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have h := ((((hasDerivAt_id (r : ℂ)).sub ((hasDerivAt_id (r : ℂ)).inv hn)).div_const
    (2 : ℂ)).sub_const (β : ℂ)).div (hasDerivAt_id (r : ℂ)) hn
  have h' : HasDerivAt (fun z : ℂ => ((z - z⁻¹) / 2 - (β : ℂ)) / z) _ (r : ℂ) := h
  simp only [Pi.sub_def, Pi.inv_apply, id_eq] at h'
  rw [h'.deriv, hb, hc]
  field_simp [hn]
  ring

/-- The saddle inverse is an analytic saddle map for every real `β`: it solves
`a(t(u)) - a(e^γ) = -u²/2` for the phase `a(t) = (t + t⁻¹)/2 - β log t`, with `t(0) = e^γ`,
`γ = arsinh β`, and `t'(0) = i e^γ/√(cosh γ)`, since `a''(e^γ) = e^{-2γ} cosh γ > 0`.
Stronger than Temme (11.81)–(11.82), which assumes `β ≥ 0`. -/
theorem marcumSaddleInverse_spec' (β : ℝ) :
    IsAnalyticSaddleMap (marcumSaddlePhase β) (fun u => -u ^ 2 / 2) 0
      (_root_.Real.exp (_root_.Real.arsinh β))
      (I * _root_.Real.exp (_root_.Real.arsinh β) /
        _root_.Real.sqrt (_root_.Real.cosh (_root_.Real.arsinh β)))
      (marcumSaddleInverse β) := by
  let γ := _root_.Real.arsinh β
  let r := _root_.Real.exp γ
  let c := _root_.Real.cosh γ
  let d := I * (r : ℂ) / (_root_.Real.sqrt c : ℂ)
  have hr : 0 < r := _root_.Real.exp_pos _
  have hc : 0 < c := _root_.Real.cosh_pos _
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hs : (_root_.Real.sqrt c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (_root_.Real.sqrt_pos.mpr hc).ne'
  have hG : AnalyticAt ℂ (fun u : ℂ => -u ^ 2 / 2) 0 := by fun_prop
  have hG' : deriv (fun u : ℂ => -u ^ 2 / 2) 0 = 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).pow 2).neg.div_const 2).deriv
    norm_num only [id_eq, pow_one, Nat.cast_ofNat, mul_zero, neg_zero, zero_div] at h
    simpa only [Pi.neg_def, Pi.pow_def, id_eq] using h
  have hG'' : iteratedDeriv 2 (fun u : ℂ => -u ^ 2 / 2) 0 = -1 := by
    have he : (fun u : ℂ => -u ^ 2 / 2) = fun u => (-1 / 2 : ℂ) * u ^ 2 := by
      funext u
      ring
    rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    norm_num
  have hf := marcumSaddlePhase_derivatives β
  change deriv (marcumSaddlePhase β) (r : ℂ) = 0 ∧
    iteratedDeriv 2 (marcumSaddlePhase β) (r : ℂ) = (c : ℂ) / (r : ℂ) ^ 2 at hf
  have hF : AnalyticAt ℂ (marcumSaddlePhase β) (r : ℂ) :=
    analyticAt_marcumSaddlePhase (Or.inl (by simpa only [ofReal_re] using hr))
  change IsAnalyticSaddleMap (marcumSaddlePhase β) (fun u => -u ^ 2 / 2) 0
    (r : ℂ) d (marcumSaddleInverse β)
  rw [marcumSaddleInverse_def, quadraticInverse_def]
  apply Complex.analyticSaddleMap_spec hF hG hf.1 hG'
    (by rw [hf.2]; exact div_ne_zero hc' (pow_ne_zero _ hr'))
    (div_ne_zero (mul_ne_zero I_ne_zero hr') hs)
  rw [hf.2, hG'']
  have hC : (_root_.Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := by
    exact_mod_cast _root_.Real.sq_sqrt hc.le
  rw [div_pow, mul_pow, I_sq, hC]
  field_simp [hc', hr']

-- Keep Temme's hypothesis in the source form; the primed theorem drops it.
-- `_hβ` is a hypothesis of the source statement; the proof does not use it.
/-- The saddle inverse is an analytic saddle map for `β ≥ 0`: it solves
`a(t(u)) - a(e^γ) = -u²/2` for the phase `a(t) = (t + t⁻¹)/2 - β log t`, with `t(0) = e^γ`,
`γ = arsinh β`, and `t'(0) = i e^γ/√(cosh γ)` (Temme (11.81)–(11.82)). The sign of `β` is not
needed; see `marcumSaddleInverse_spec'`. -/
theorem marcumSaddleInverse_spec {β : ℝ} (_hβ : 0 ≤ β) :
    IsAnalyticSaddleMap (marcumSaddlePhase β) (fun u => -u ^ 2 / 2) 0
      (_root_.Real.exp (_root_.Real.arsinh β))
      (I * _root_.Real.exp (_root_.Real.arsinh β) /
        _root_.Real.sqrt (_root_.Real.cosh (_root_.Real.arsinh β)))
      (marcumSaddleInverse β) :=
  marcumSaddleInverse_spec' β

/-- The pole coordinate solves its defining quadratic equation for all real `β` and `ρ`:
`u₀²/2 = cosh(log ρ) - cosh γ + (γ - log ρ) β` with `γ = arsinh β`. The radicand is
nonnegative by convexity of `cosh` (`e^x ≥ 1 + x` at `±(log ρ - γ)`), and `Real.log` is total.
Stronger than Temme (11.82), which assumes `β ≥ 0` and `ρ > 0`. -/
theorem Real.marcumPoleCoordinate_sq' (β ρ : ℝ) :
    Real.marcumPoleCoordinate β ρ ^ 2 / 2 =
      _root_.Real.cosh (_root_.Real.log ρ) - _root_.Real.cosh (_root_.Real.arsinh β) +
        (_root_.Real.arsinh β - _root_.Real.log ρ) * β := by
  set γ := _root_.Real.arsinh β with hγ
  set θ := _root_.Real.log ρ with hθ
  have hR : 0 ≤ _root_.Real.cosh θ - _root_.Real.cosh γ + (γ - θ) * _root_.Real.sinh γ := by
    have h1 := _root_.Real.add_one_le_exp (θ - γ)
    have h2 := _root_.Real.add_one_le_exp (γ - θ)
    have e1 : _root_.Real.exp θ = _root_.Real.exp γ * _root_.Real.exp (θ - γ) := by
      rw [← _root_.Real.exp_add]; ring_nf
    have e2 : _root_.Real.exp (-θ) = _root_.Real.exp (-γ) * _root_.Real.exp (γ - θ) := by
      rw [← _root_.Real.exp_add]; ring_nf
    rw [_root_.Real.cosh_eq, _root_.Real.cosh_eq, _root_.Real.sinh_eq, e1, e2]
    nlinarith [mul_nonneg (_root_.Real.exp_pos γ).le (sub_nonneg.2 h1),
      mul_nonneg (_root_.Real.exp_pos (-γ)).le (sub_nonneg.2 h2)]
  have hs : _root_.Real.sinh γ = β := _root_.Real.sinh_arsinh β
  rw [Real.marcumPoleCoordinate_def, ← hγ, ← hθ, mul_pow,
    _root_.Real.sq_sqrt (by linarith), ← hs]
  rcases lt_trichotomy γ θ with h | h | h
  · rw [sign_neg (sub_neg.2 h), SignType.coe_neg_one]; ring
  · rw [h, sub_self, sign_zero, SignType.coe_zero]; ring
  · rw [sign_pos (sub_pos.2 h), SignType.coe_one]; ring

-- Keep Temme's hypotheses in the source form; the primed theorem drops them.
-- `_hβ`, `_hρ` are hypotheses of the source statement; the proof does not use them.
/-- The pole coordinate solves its defining quadratic equation:
`u₀²/2 = cosh(log ρ) - cosh γ + (γ - log ρ) β` with `γ = arsinh β`, for `β ≥ 0` and `ρ > 0`
(Temme (11.82)). The hypotheses are not needed; see `Real.marcumPoleCoordinate_sq'`. -/
theorem Real.marcumPoleCoordinate_sq {β ρ : ℝ} (_hβ : 0 ≤ β) (_hρ : 0 < ρ) :
    Real.marcumPoleCoordinate β ρ ^ 2 / 2 =
      _root_.Real.cosh (_root_.Real.log ρ) - _root_.Real.cosh (_root_.Real.arsinh β) +
        (_root_.Real.arsinh β - _root_.Real.log ρ) * β :=
  Real.marcumPoleCoordinate_sq' β ρ

/-- The hyperbolic cosine lies strictly above its tangent away from contact. -/
private theorem cosh_sub_tangent_pos {γ θ : ℝ} (h : γ ≠ θ) :
    0 < _root_.Real.cosh θ - _root_.Real.cosh γ + (γ - θ) * _root_.Real.sinh γ := by
  have h₁ := _root_.Real.add_one_lt_exp (sub_ne_zero.mpr h.symm)
  have h₂ := _root_.Real.add_one_le_exp (γ - θ)
  have e₁ : _root_.Real.exp θ = _root_.Real.exp γ * _root_.Real.exp (θ - γ) := by
    rw [← _root_.Real.exp_add]
    congr 1
    ring
  have e₂ : _root_.Real.exp (-θ) = _root_.Real.exp (-γ) * _root_.Real.exp (γ - θ) := by
    rw [← _root_.Real.exp_add]
    congr 1
    ring
  rw [_root_.Real.cosh_eq, _root_.Real.cosh_eq, _root_.Real.sinh_eq, e₁, e₂]
  nlinarith only [mul_pos (_root_.Real.exp_pos γ) (sub_pos.mpr h₁),
    mul_nonneg (_root_.Real.exp_pos (-γ)).le (sub_nonneg.mpr h₂)]

/-- Characterize the vanishing pole coordinate in terms of the logarithmic ratio. -/
private theorem marcumPoleCoordinate_eq_zero_iff_log {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    Real.marcumPoleCoordinate β ρ = 0 ↔ _root_.Real.log ρ = _root_.Real.arsinh β := by
  let γ := _root_.Real.arsinh β
  let θ := _root_.Real.log ρ
  have hs : _root_.Real.sinh γ = β := _root_.Real.sinh_arsinh β
  have h := Real.marcumPoleCoordinate_sq hβ hρ
  change _ ^ 2 / 2 = _root_.Real.cosh θ - _root_.Real.cosh γ + (γ - θ) * β at h
  rw [show (γ - θ) * β = (γ - θ) * _root_.Real.sinh γ by rw [hs]] at h
  constructor
  · intro hzero
    rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at h
    by_contra hne
    exact (cosh_sub_tangent_pos (Ne.symm hne)).ne' h.symm
  · intro hEq
    change θ = γ at hEq
    rw [hEq, sub_self, sub_self, zero_mul, add_zero] at h
    have H : Real.marcumPoleCoordinate β ρ ^ 2 = 0 := by linarith
    by_contra hp
    exact pow_ne_zero _ hp H

/-- For `β ≥ 0` and `ρ > 0` the pole-subtracted amplitude is analytic at `u = 0`, also on the
transition `u₀ = 0` (Temme (11.82)–(11.83)). -/
theorem analyticAt_marcumSaddleAmplitude {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    AnalyticAt ℂ (marcumSaddleAmplitude β ρ) 0 := by
  let g := marcumSaddleInverse β
  let r := _root_.Real.exp (_root_.Real.arsinh β)
  let c := _root_.Real.cosh (_root_.Real.arsinh β)
  let η := Real.marcumPoleCoordinate β ρ
  have hg := marcumSaddleInverse_spec' β
  have hgr : g 0 = (r : ℂ) := hg.value
  have hη : η = 0 ↔ ρ = r := by
    rw [marcumPoleCoordinate_eq_zero_iff_log hβ hρ]
    constructor
    · intro he
      rw [← _root_.Real.exp_log hρ, he]
    · rintro rfl
      exact _root_.Real.log_exp _
  have hr : 0 < r := _root_.Real.exp_pos _
  have hc : 0 < c := _root_.Real.cosh_pos _
  have hderiv : deriv g 0 ≠ 0 := by
    rw [show deriv g 0 = I * (r : ℂ) / (_root_.Real.sqrt c : ℂ) from hg.derivative]
    exact div_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hr.ne'))
      (ofReal_ne_zero.mpr (_root_.Real.sqrt_pos.mpr hc).ne')
  by_cases he : ρ = r
  · have hzero := hη.mpr he
    let f : ℂ → ℂ := fun u => g u - (ρ : ℂ)
    have hF : AnalyticAt ℂ f 0 := hg.analyticAt.sub analyticAt_const
    have hF₀ : f 0 = 0 := by dsimp only [f]; rw [hgr, he, sub_self]
    have hF' : deriv f 0 ≠ 0 := by
      dsimp only [f]
      rwa [deriv_sub_const]
    have hord : meromorphicOrderAt f 0 = (1 : WithTop ℤ) := by
      rw [hF.meromorphicOrderAt_eq, hF.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hF₀ hF']
      simp
    let F (u : ℂ) := _root_.logDeriv f u - u⁻¹
    let B (u : ℂ) := if u = 0 then limUnder (𝓝[≠] (0 : ℂ)) F else F u
    have hB : AnalyticAt ℂ B 0 := by
      have ha := hF.meromorphicAt.analyticAt_logDeriv_sub_principalPart_filled hord
      simpa only [B, F, sub_zero, Int.cast_one, one_mul] using ha
    have hBlim : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (B 0)) := by
      refine (hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact ite_eq_right hu
    have hs (u : ℂ) : deriv g u / ((ρ : ℂ) - g u) + u⁻¹ = -F u := by
      dsimp only [F, f]
      rw [logDeriv_apply, deriv_sub_const, ← neg_sub, div_neg]
      ring
    have hAmp (u : ℂ) : marcumSaddleAmplitude β ρ u = -B u := by
      have hη₀ : Real.marcumPoleCoordinate β ρ = 0 := hzero
      simp only [marcumSaddleAmplitude_def, hη₀, ofReal_zero, mul_zero, sub_zero]
      by_cases hu : u = 0
      · subst u
        rw [ite_eq_left rfl]
        have hN := hBlim.neg.congr' (Eventually.of_forall fun u => (hs u).symm)
        exact hN.limUnder_eq
      · rw [ite_eq_right hu]
        simp only [B, hu, ↓reduceIte]
        exact hs u
    rw [funext hAmp]
    exact hB.neg
  · have hne : η ≠ 0 := fun h => he (hη.mp h)
    have hden : (ρ : ℂ) - g 0 ≠ 0 := by
      rw [hgr]
      exact sub_ne_zero.mpr (by exact_mod_cast he)
    have hηI : I * (η : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hne)
    have hp : (0 : ℂ) - I * (η : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hηI)
    have hA := (hg.analyticAt.deriv.div (analyticAt_const.sub hg.analyticAt) hden).add
      ((analyticAt_id.sub analyticAt_const).inv hp)
    apply hA.congr
    filter_upwards [eventually_ne_nhds (Ne.symm hηI)] with u hu
    rw [marcumSaddleAmplitude_def, ite_eq_right hu]
    rfl

/-- Conjugation symmetry of the local inverse at the saddle. -/
private theorem marcumSaddleInverse_conj {β : ℝ} :
    marcumSaddleInverse β =ᶠ[𝓝 (0 : ℂ)] fun u => conj (marcumSaddleInverse β (conj (-u))) := by
  let γ := _root_.Real.arsinh β
  let r := _root_.Real.exp γ
  let c := _root_.Real.cosh γ
  have hr : 0 < r := _root_.Real.exp_pos _
  have hc : 0 < c := _root_.Real.cosh_pos _
  have hz : (r : ℂ) ∈ slitPlane := Or.inl (by simpa only [ofReal_re] using hr)
  have hg : IsAnalyticSaddleMap (marcumSaddlePhase β) (fun u => -u ^ 2 / 2) 0 (r : ℂ)
      (I * ((r / _root_.Real.sqrt c : ℝ) : ℂ)) (marcumSaddleInverse β) := by
    simpa only [ofReal_div, div_eq_mul_inv, ofReal_mul, ofReal_inv, mul_assoc, r, c, γ] using
      marcumSaddleInverse_spec' β
  have hderiv := marcumSaddlePhase_derivatives β
  change deriv (marcumSaddlePhase β) (r : ℂ) = 0 ∧
    iteratedDeriv 2 (marcumSaddlePhase β) (r : ℂ) = (c : ℂ) / (r : ℂ) ^ 2 at hderiv
  have hD₂ : iteratedDeriv 2 (marcumSaddlePhase β) (r : ℂ) ≠ 0 := by
    rw [hderiv.2]
    exact div_ne_zero (ofReal_ne_zero.mpr hc.ne') (pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne'))
  have hα : r / _root_.Real.sqrt c ≠ 0 := div_ne_zero hr.ne' (_root_.Real.sqrt_pos.mpr hc).ne'
  apply hg.eventuallyEq_conj_neg (analyticAt_marcumSaddlePhase hz) hderiv.1 hD₂ hα
  filter_upwards [isOpen_slitPlane.mem_nhds hz] with z hzs
  have htwo : conj (2 : ℂ) = 2 := by
    simpa only [ofReal_ofNat] using conj_ofReal (2 : ℝ)
  simp only [marcumSaddlePhase_def, map_div₀, map_add, map_inv₀, map_sub, map_mul,
    conj_ofReal, htwo, ← log_conj _ (slitPlane_arg_ne_pi hzs)]

/-- Conjugation symmetry of the saddle amplitude. -/
private theorem marcumSaddleAmplitude_conj {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    marcumSaddleAmplitude β ρ =ᶠ[𝓝 (0 : ℂ)]
      fun u => -conj (marcumSaddleAmplitude β ρ (conj (-u))) := by
  let g := marcumSaddleInverse β
  let A := marcumSaddleAmplitude β ρ
  let η := Real.marcumPoleCoordinate β ρ
  let w (u : ℂ) := conj (-u)
  have hw (u : ℂ) : w (w u) = u := by simp [w]
  have hwη : w (I * (η : ℂ)) = I * (η : ℂ) := by
    simp [w, map_mul]
  have hAg : AnalyticAt ℂ A 0 := analyticAt_marcumSaddleAmplitude hβ hρ
  have hA' : AnalyticAt ℂ (fun u => -conj (A (w u))) 0 := by
    have H : AnalyticAt ℂ (conj ∘ A ∘ conj) 0 := by
      simpa only [map_zero] using analyticAt_conj_comp_conj hAg
    exact (H.comp_of_eq analyticAt_id.neg (neg_zero : -(0 : ℂ) = 0)).neg
  have hgn : g =ᶠ[𝓝 (0 : ℂ)] fun u => conj (g (w u)) := marcumSaddleInverse_conj
  have hderiv (u : ℂ) : deriv (fun v => conj (g (w v))) u = -conj (deriv g (w u)) := by
    change deriv (fun v : ℂ => (conj ∘ g ∘ conj) (-v)) u = _
    have H := iteratedDeriv_comp_neg 1 (conj ∘ g ∘ conj) u
    simp only [iteratedDeriv_one] at H
    rw [deriv_conj_conj] at H
    simpa only [pow_one, smul_eq_mul, neg_one_mul, Function.comp_def, w] using H
  have hne : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ I * (η : ℂ) := by
    by_cases h : I * (η : ℂ) = 0
    · rw [h]
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun he => hu (by rw [he]; exact Set.mem_singleton (0 : ℂ))
    · exact eventually_ne_nhdsWithin (Ne.symm h)
  have hE : A =ᶠ[𝓝[≠] (0 : ℂ)] fun u => -conj (A (w u)) := by
    filter_upwards [hgn.filter_mono nhdsWithin_le_nhds,
      hgn.deriv.filter_mono nhdsWithin_le_nhds, hne] with u hgu hgd hu
    have hwu : w u ≠ I * (η : ℂ) := by
      intro he
      apply hu
      have H := congrArg w he
      rwa [hw, hwη] at H
    change marcumSaddleAmplitude β ρ u = -conj (marcumSaddleAmplitude β ρ (w u))
    rw [marcumSaddleAmplitude_def, ite_eq_right hu, marcumSaddleAmplitude_def, ite_eq_right hwu]
    change deriv g u / ((ρ : ℂ) - g u) + (u - I * (η : ℂ))⁻¹ =
      -conj (deriv g (w u) / ((ρ : ℂ) - g (w u)) + (w u - I * (η : ℂ))⁻¹)
    rw [hgd, hderiv, hgu]
    simp only [map_add, map_div₀, map_sub, conj_ofReal, map_inv₀]
    have wIm : conj (w u) - conj (I * (η : ℂ)) = -(u - I * (η : ℂ)) := by
      simp only [w, conj_conj, map_mul, conj_I, conj_ofReal]
      ring
    change -conj (deriv g (w u)) / ((ρ : ℂ) - conj (g (w u))) + (u - I * (η : ℂ))⁻¹ =
      -(conj (deriv g (w u)) / ((ρ : ℂ) - conj (g (w u))) + (conj (w u) - conj (I * (η : ℂ)))⁻¹)
    rw [wIm, inv_neg]
    ring
  exact (hAg.frequently_eq_iff_eventually_eq hA').mp hE.frequently

/-- For `β ≥ 0` and `ρ > 0` the even coefficients `c_{2n}` are real, by the symmetry
`t(-ū) = conj t(u)` (Temme (11.83)). -/
theorem im_marcumSaddleCoefficient_even (n : ℕ) {β ρ : ℝ}
    (hβ : 0 ≤ β) (hρ : 0 < ρ) : (marcumSaddleCoefficient (2 * n) β ρ).im = 0 := by
  let A := marcumSaddleAmplitude β ρ
  have E := (marcumSaddleAmplitude_conj hβ hρ).iteratedDeriv_eq (2 * n)
  change iteratedDeriv (2 * n) A 0 =
    iteratedDeriv (2 * n) (fun u : ℂ => -((conj ∘ A ∘ conj) (-u))) 0 at E
  rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_neg, iteratedDeriv_conj_comp_conj, neg_zero] at E
  simp only [pow_mul, neg_sq, one_pow, one_smul, Function.comp_def, map_zero] at E
  have he := congrArg Complex.re E
  simp only [neg_re, conj_re] at he
  have him : (iteratedDeriv (2 * n) A 0).re = 0 := by linarith
  rw [marcumSaddleCoefficient_def]
  change ((iteratedDeriv (2 * n) A 0) / (I * ((2 * n).factorial : ℂ))).im = 0
  simp [Complex.div_im, mul_re, him]

/-- Continuity of the regularized gamma function in the shape parameter. -/
private theorem continuousAt_regularizedGamma_shape {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ContinuousAt (fun b : ℝ => TauCeti.regularizedGamma b y) a := by
  let F (b t : ℝ) := t ^ (b - 1) * _root_.Real.exp (-t)
  let G (t : ℝ) := t ^ (a / 2 - 1) + (max 1 y) ^ a
  have hG : IntervalIntegrable G volume 0 y :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a / 2 - 1)).add
      intervalIntegrable_const
  have hθ : ContinuousAt (fun b : ℝ => ∫ t in (0 : ℝ)..y, F b t) a := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (Eventually.of_forall fun b => by dsimp only [F]; fun_prop) ?_ hG ?_
    · filter_upwards [Ioo_mem_nhds (half_lt_self ha) (lt_add_one a)] with b hb
      exact ae_of_all _ fun t ht => by
        rw [uIoc_of_le hy.le] at ht
        have htp : 0 < t := ht.1
        have hn : 0 ≤ t ^ (b - 1) := _root_.Real.rpow_nonneg htp.le _
        dsimp only [F, G]
        rw [_root_.Real.norm_of_nonneg (mul_nonneg hn (_root_.Real.exp_pos _).le)]
        have hExp : _root_.Real.exp (-t) ≤ 1 :=
          _root_.Real.exp_le_one_iff.mpr (neg_nonpos.mpr htp.le)
        refine (mul_le_of_le_one_right hn hExp).trans ?_
        by_cases ht1 : t ≤ 1
        · exact (_root_.Real.rpow_le_rpow_of_exponent_ge htp ht1 (by linarith [hb.1])).trans
            (le_add_of_nonneg_right
              (_root_.Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _))
        · have ht1' : 1 ≤ t := (lt_of_not_ge ht1).le
          have hexp : b - 1 ≤ a := by linarith [hb.2]
          refine (_root_.Real.rpow_le_rpow_of_exponent_le ht1' hexp).trans ?_
          exact (_root_.Real.rpow_le_rpow htp.le (ht.2.trans (le_max_right _ _)) ha.le).trans
            (le_add_of_nonneg_left (_root_.Real.rpow_nonneg htp.le _))
    · exact ae_of_all _ fun t ht => by
        rw [uIoc_of_le hy.le] at ht
        have hSub : Continuous (fun b : ℝ => b - 1) := continuous_id.sub continuous_const
        have h : Continuous (fun b : ℝ => t ^ (b - 1)) :=
          (_root_.Real.continuous_const_rpow ht.1.ne').comp hSub
        exact (h.mul (continuous_const : Continuous fun _ : ℝ => _root_.Real.exp (-t))).continuousAt
  have hΓ : ContinuousAt _root_.Real.Gamma a := by
    apply _root_.Real.differentiableAt_Gamma _ |>.continuousAt
    intro n e
    linarith [Nat.cast_nonneg (α := ℝ) n]
  simp_rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hy.le]
  exact hθ.div hΓ (_root_.Real.Gamma_pos_of_pos ha).ne'

/-- Continuity of Marcum Q in its order. -/
private theorem continuousAt_marcumQ_shape {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 < y) :
    ContinuousAt (fun b : ℝ => marcumQ b x y) a := by
  rw [ContinuousAt]
  simp_rw [marcumQ_def]
  refine tendsto_tsum_of_dominated_convergence (hasSum_poissonWeight x).summable (fun n => ?_) ?_
  · have hAdd : ContinuousAt (fun b : ℝ => b + (n : ℝ)) a :=
      continuousAt_id.add continuousAt_const
    have hPos : 0 < a + (n : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n)
    have H : ContinuousAt (fun b : ℝ => TauCeti.regularizedGamma (b + n) y) a :=
      (continuousAt_regularizedGamma_shape hPos hy).comp_of_eq hAdd rfl
    exact (continuousAt_const.mul (continuousAt_const.sub H)).tendsto
  · exact Eventually.of_forall fun b n => by
      have h := poissonWeight_nonneg hx n
      have hP : 0 ≤ 1 - TauCeti.regularizedGamma (b + n) y :=
        sub_nonneg.mpr (TauCeti.regularizedGamma_le_one _ _)
      rw [_root_.Real.norm_of_nonneg (mul_nonneg h hP)]
      exact mul_le_of_le_one_right h (sub_le_self _ (TauCeti.regularizedGamma_nonneg _ _))

/-- For `x, y > 0`, `Q_μ(x,y) → Q₀(x,y)` as `μ → 0⁺`, with `Q₀ = Real.marcumQZeroOrder`
(Temme, after (11.83)). -/
theorem Real.tendsto_marcumQ_zero_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun μ : ℝ => marcumQ μ x y) (𝓝[>] 0) (𝓝 (Real.marcumQZeroOrder x y)) := by
  let ξ := (2 * _root_.Real.sqrt (x * y) : ℝ)
  let A (μ : ℝ) := (y / x) ^ (μ / 2) * _root_.Real.exp (-x - y) *
    (DLMF.Bessel.besselI (μ : ℂ) (ξ : ℂ)).re
  let F (μ : ℝ) := marcumQ (μ + 1) x y - A μ
  have hξ : 0 < ξ := mul_pos (by norm_num) (_root_.Real.sqrt_pos.mpr (mul_pos hx hy))
  have hB : Continuous (fun μ : ℝ => (DLMF.Bessel.besselI (μ : ℂ) (ξ : ℂ)).re) :=
    continuous_re.comp
      ((DLMF.Bessel.differentiable_besselI_order (ofReal_ne_zero.mpr hξ.ne')).continuous.comp
        continuous_ofReal)
  have hP : Continuous (fun μ : ℝ => (y / x) ^ (μ / 2)) := by
    exact (_root_.Real.continuous_const_rpow (div_pos hy hx).ne').comp (continuous_id.div_const 2)
  have ha : ContinuousAt A 0 := ((hP.mul continuous_const).mul hB).continuousAt
  have hQ : ContinuousAt (fun μ : ℝ => marcumQ (μ + 1) x y) 0 := by
    have H := continuousAt_marcumQ_shape (a := 1) one_pos hx.le hy
    have H' : ContinuousAt (fun b : ℝ => b + 1) 0 :=
      continuousAt_id.add continuousAt_const
    exact H.comp_of_eq H' (zero_add 1)
  have hF : ContinuousAt F 0 := hQ.sub ha
  have h₀ : F 0 = Real.marcumQZeroOrder x y := by
    simp [F, A, ξ, Real.marcumQZeroOrder_def]
  rw [← h₀]
  refine (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have h := congrArg Complex.re (marcumQ_add_one hμ hx hy)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] at h
  exact sub_eq_of_eq_add h

/-- Express the scaled hyperbolic sine of the logarithmic ratio in the original coordinates. -/
private theorem marcumXi_mul_sinh_log_rho {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.marcumXi x y * _root_.Real.sinh (_root_.Real.log (Real.marcumRho x y)) = y - x := by
  have hρ : 0 < Real.marcumRho x y := by
    rw [Real.marcumRho_def]
    exact _root_.Real.sqrt_pos.mpr (div_pos hy hx)
  rw [_root_.Real.sinh_log hρ, Real.marcumXi_def, Real.marcumRho_def,
    _root_.Real.sqrt_mul hx.le, _root_.Real.sqrt_div hy.le, inv_div]
  calc
    _ = _root_.Real.sqrt y ^ 2 - _root_.Real.sqrt x ^ 2 := by
      field_simp [(_root_.Real.sqrt_pos.mpr hx).ne', (_root_.Real.sqrt_pos.mpr hy).ne']
    _ = _ := by rw [_root_.Real.sq_sqrt hx.le, _root_.Real.sq_sqrt hy.le]

/-- For `μ ≥ 0` and `x, y > 0` the pole coordinate `u₀(μ/ξ, ρ)` vanishes exactly on the
transition line `y = x + μ` (Temme (11.82)). -/
theorem Real.marcumPoleCoordinate_eq_zero_iff {μ x y : ℝ}
    (hμ : 0 ≤ μ) (hx : 0 < x) (hy : 0 < y) :
    Real.marcumPoleCoordinate (μ / Real.marcumXi x y) (Real.marcumRho x y) = 0 ↔
      y = x + μ := by
  have hXi : 0 < Real.marcumXi x y := by
    rw [Real.marcumXi_def]
    exact mul_pos (by norm_num) (_root_.Real.sqrt_pos.mpr (mul_pos hx hy))
  have hρ : 0 < Real.marcumRho x y := by
    rw [Real.marcumRho_def]
    exact _root_.Real.sqrt_pos.mpr (div_pos hy hx)
  rw [marcumPoleCoordinate_eq_zero_iff_log (div_nonneg hμ hXi.le) hρ]
  have he := marcumXi_mul_sinh_log_rho hx hy
  constructor
  · intro h
    rw [h, _root_.Real.sinh_arsinh, mul_div_cancel₀ _ hXi.ne'] at he
    linarith
  · intro h
    apply _root_.Real.sinh_injective
    rw [_root_.Real.sinh_arsinh, eq_div_iff hXi.ne', mul_comm, he, h]
    ring

/-- The uniform expansion of the Marcum function (Temme (11.83)): for every `N` and `B > 0`
there are `C, R > 0` such that for `ξ ≥ R`, `μ ≥ 0` and `|log ρ| ≤ B`, with `x = ξ/(2ρ)`,
`y = ξρ/2` and `β = μ/ξ`,
`|Q_μ(x,y) - erfc(-u₀√(ξ/2))/2 - e^{-ξu₀²/2}/√(2πξ) ∑_{n<N} (2n-1)!! c_{2n}/ξⁿ|
  ≤ C e^{-ξu₀²/2} ξ^{-N-1/2}`.
At `μ = 0` the left side uses the order-zero value `Real.marcumQZeroOrder`. -/
theorem exists_marcumQ_variable_order_uniform_remainder (N : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ξ μ ρ : ℝ,
      R ≤ ξ → 0 ≤ μ → 0 < ρ → |(_root_.Real.log ρ)| ≤ B →
      let x := ξ / (2 * ρ)
      let y := ξ * ρ / 2
      let β := μ / ξ
      let u₀ := Real.marcumPoleCoordinate β ρ
      ‖((if μ = 0 then Real.marcumQZeroOrder x y else marcumQ μ x y : ℝ) : ℂ) -
        DLMF.Confluent.erfc (-u₀ * _root_.Real.sqrt (ξ / 2)) / 2 -
        (_root_.Real.exp (-ξ * u₀ ^ 2 / 2) /
          _root_.Real.sqrt (2 * π * ξ) : ℝ) *
          ∑ n ∈ range N, ((2 * n - 1).doubleFactorial : ℂ) *
            marcumSaddleCoefficient (2 * n) β ρ / (ξ : ℂ) ^ n‖ ≤
        C * _root_.Real.exp (-ξ * u₀ ^ 2 / 2) * ξ ^ (-(N : ℝ) - 1 / 2) := by
  sorry

end DLMF.Statistical
