/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.MarcumFixedOrder
public import DLMFMathlib.Analysis.Analytic.QuadraticInverse
public import Mathlib.Analysis.SpecialFunctions.Arsinh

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
open scoped Real Topology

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
  sorry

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

/-- For `β ≥ 0` and `ρ > 0` the pole-subtracted amplitude is analytic at `u = 0`, also on the
transition `u₀ = 0` (Temme (11.82)–(11.83)). -/
theorem analyticAt_marcumSaddleAmplitude {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    AnalyticAt ℂ (marcumSaddleAmplitude β ρ) 0 := by
  sorry

/-- For `β ≥ 0` and `ρ > 0` the even coefficients `c_{2n}` are real, by the symmetry
`t(-ū) = conj t(u)` (Temme (11.83)). -/
theorem im_marcumSaddleCoefficient_even (n : ℕ) {β ρ : ℝ}
    (hβ : 0 ≤ β) (hρ : 0 < ρ) : (marcumSaddleCoefficient (2 * n) β ρ).im = 0 := by
  sorry

/-- For `x, y > 0`, `Q_μ(x,y) → Q₀(x,y)` as `μ → 0⁺`, with `Q₀ = Real.marcumQZeroOrder`
(Temme, after (11.83)). -/
theorem Real.tendsto_marcumQ_zero_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun μ : ℝ => marcumQ μ x y) (𝓝[>] 0) (𝓝 (Real.marcumQZeroOrder x y)) := by
  sorry

/-- For `μ ≥ 0` and `x, y > 0` the pole coordinate `u₀(μ/ξ, ρ)` vanishes exactly on the
transition line `y = x + μ` (Temme (11.82)). -/
theorem Real.marcumPoleCoordinate_eq_zero_iff {μ x y : ℝ}
    (hμ : 0 ≤ μ) (hx : 0 < x) (hy : 0 < y) :
    Real.marcumPoleCoordinate (μ / Real.marcumXi x y) (Real.marcumRho x y) = 0 ↔
      y = x + μ := by
  sorry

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
