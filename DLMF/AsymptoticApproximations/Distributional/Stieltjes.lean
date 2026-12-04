/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.Analysis.Complex.SlitPlane

public import DLMF.AsymptoticApproximations.Distributional.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import DLMF.Gamma.ComplexBinet
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMFMathlib.Analysis.Complex.IteratedDeriv
import DLMF.Gamma.BetaFunction.ParameterIntegrals
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import DLMF.AsymptoticApproximations.Distributional.DivergentIntegrals

/-!
# The Stieltjes transform (DLMF §2.6(ii))

The distributional derivation of the asymptotic expansion of a Stieltjes transform (§2.6(ii)).
The example `S(x) = ∫₀^∞ (1+t)^{-1/3}/(x+t) dt` of DLMF §2.6(i) lives in
`DLMF.AsymptoticApproximations.Distributional.DivergentIntegrals`.

## Main results

* `functionPairing_eq_of_lt_one`, `functionPairing_eq_of_eq_one`: the distributional
  identities 2.6.17 (`0 < α < 1`) and 2.6.20 (`α = 1`).
* `tendsto_powPairing_stieltjesTestFunction`, `tendsto_logPowPairing_stieltjesTestFunction`,
  `tendsto_functionPairing_stieltjesTestFunction`, `tendsto_functionPairing_stieltjesTestFunction'`,
  `tendsto_remainderPairing_stieltjesTestFunction`: the limits 2.6.23–2.6.26.
* `stieltjesTransform_eq_of_lt_one`, `stieltjesTransform_eq_of_eq_one`: the expansions with
  exact remainder 2.6.27–2.6.30.

## Implementation notes

The Mellin transform of `f` and its analytic continuation (DLMF §2.5(ii)) enter through a
function `M` that is holomorphic on the right half-plane minus the poles `k + α` and agrees
with Mathlib's `mellin f` on the strip of convergence `0 < ℜz < α`; such an `M` is unique.
The test functions are Mathlib's Schwartz functions `𝓢(ℝ, ℂ)` (DLMF's space `𝒯`).

## Upstream results

The slit-plane estimates use `TauCeti.ofReal_add_mem_slitPlane` from
`TauCeti.Analysis.Complex.SlitPlane`.

-/

public noncomputable section

open MeasureTheory Set Real Filter Asymptotics Finset
open scoped Topology Nat

namespace DLMF.AsymptoticApproximations

/-! ### §2.6(ii) Stieltjes transform -/

/-- DLMF 2.6.17 (with 2.6.18 and 2.6.19): for `0 < α < 1` and `n ≥ 1`, the distribution
associated with `f` decomposes as
`⟨f, φ⟩ = ∑_{s<n} a_s ⟨t^{-s-α}, φ⟩ - ∑_{s=1}^{n} c_s ⟨δ^{(s-1)}, φ⟩ + ⟨f_n, φ⟩`
for every Schwartz function `φ`, with `c_s = (-1)^s 𝓜f(s)/(s-1)!`. In the language of
distributions this is DLMF 2.6.41. -/
@[dlmf 2.6.E17, dlmf 2.6.E41]
theorem functionPairing_eq_of_lt_one {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) (hα : α < 1) {M : ℂ → ℂ} (hM : IsMellinContinuation f α M)
    {n : ℕ} (hn : 1 ≤ n) (u : SchwartzMap ℝ ℂ) :
    functionPairing f u =
      ∑ s ∈ range n, a s * powPairing α s u -
        ∑ s ∈ Icc 1 n, stieltjesDeltaCoeff M s * diracDerivPairing (s - 1) u +
        remainderPairing n (stieltjesRemainder f α a n) u := by
  sorry

/-- DLMF 2.6.20 (with 2.6.21): for `α = 1` and `n ≥ 1`,
`⟨f, φ⟩ = ∑_{s<n} a_s ⟨t^{-s-1}, φ⟩ - ∑_{s=1}^{n} d_s ⟨δ^{(s-1)}, φ⟩ + ⟨f_n, φ⟩`
for every Schwartz function `φ`, with `d_{s+1}` as in 2.6.21. In the language of
distributions this is DLMF 2.6.42. -/
@[dlmf 2.6.E20, dlmf 2.6.E42]
theorem functionPairing_eq_of_eq_one {f : ℝ → ℂ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f 1 a) {M : ℂ → ℂ} (hM : IsMellinContinuation f 1 M)
    {n : ℕ} (hn : 1 ≤ n) (u : SchwartzMap ℝ ℂ) :
    functionPairing f u =
      ∑ s ∈ range n, a s * logPowPairing s u -
        ∑ s ∈ range n, stieltjesLogDeltaCoeff M a s * diracDerivPairing s u +
        remainderPairing n (stieltjesRemainder f 1 a n) u := by
  sorry

/-- The iterated derivatives of `φ_ε(t) = e^{-εt}/(t+z)` (Leibniz rule). -/
private lemma iteratedDeriv_stieltjesTestFunction (ε : ℝ) {z : ℂ} (n : ℕ) {t : ℝ}
    (ht : (t : ℂ) + z ≠ 0) :
    iteratedDeriv n (stieltjesTestFunction ε z) t = ∑ i ∈ range (n + 1),
      (n.choose i : ℂ) * ((-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)) *
        ((-1) ^ (n - i) * ((n - i)! : ℂ) * ((t : ℂ) + z) ^ (-1 - ((n - i : ℕ) : ℤ))) := by
  set U : Set ℂ := {w | w + z ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  set f : ℂ → ℂ := fun w => Complex.exp (-(ε : ℂ) * w)
  set g : ℂ → ℂ := fun w => (1 * w + z)⁻¹
  have hΨ : DifferentiableOn ℂ (f * g) U := fun w hw =>
    ((by fun_prop : DifferentiableAt ℂ f w).mul
      ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 1 * w + z) w).inv
        (by have hw2 : w + z ≠ 0 := hw; simpa using hw2))).differentiableWithinAt
  have he : stieltjesTestFunction ε z = fun x : ℝ => (f * g) x := by
    funext x
    simp only [stieltjesTestFunction, Pi.mul_apply, f, g, one_mul]
    rw [div_eq_mul_inv, neg_mul]
  rw [he, Complex.iteratedDeriv_comp_ofReal_of_differentiableOn hU hΨ n ht]
  have hfc : ContDiffAt ℂ n f t := by fun_prop
  have hgc : ContDiffAt ℂ n g t :=
    (contDiffAt_inv ℂ (by simpa using ht)).comp _ (by fun_prop)
  rw [iteratedDeriv_mul hfc hgc]
  refine sum_congr rfl fun i _ => ?_
  have h1 : iteratedDeriv i f t = (-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t) := by
    simp only [f]
    rw [iteratedDeriv_cexp_const_mul]
  have h2 : iteratedDeriv (n - i) g t =
      (-1) ^ (n - i) * ((n - i)! : ℂ) * ((t : ℂ) + z) ^ (-1 - ((n - i : ℕ) : ℤ)) := by
    simp only [g]
    rw [iteratedDeriv_eq_iterate, iter_deriv_inv_linear]
    simp
  rw [h1, h2]

/-- `t^{-α}/(1+t)` is integrable on `(0, ∞)` for `0 < α < 1`. -/
private lemma integrableOn_rpow_neg_div_one_add {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ => t ^ (-α) / (1 + t)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun t : ℝ => t ^ (-α)) (Ioc 0 1) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (r := -α) (by linarith)
        (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    refine hi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
      fun t ht => ?_))
    · exact ((continuousOn_id.rpow_const fun t (ht : t ∈ Ioc (0 : ℝ) 1) =>
        Or.inl (show t ≠ 0 from ht.1.ne')).div (by fun_prop)
        fun t (ht : t ∈ Ioc (0 : ℝ) 1) => by linarith [ht.1]).aestronglyMeasurable
        measurableSet_Ioc
    · have h0 := Real.rpow_pos_of_pos ht.1 (-α)
      rw [Real.norm_of_nonneg (by have := ht.1; positivity)]
      exact div_le_self h0.le (by linarith [ht.1])
  · have hi := integrableOn_Ioi_rpow_of_lt (a := -α - 1) (by linarith) one_pos
    refine hi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun t (ht : 1 < t) => ?_))
    · exact ((continuousOn_id.rpow_const fun t (ht : 1 < t) =>
        Or.inl (show t ≠ 0 by linarith)).div
        (by fun_prop) fun t (ht : 1 < t) => by linarith).aestronglyMeasurable measurableSet_Ioi
    · have ht0 : 0 < t := by linarith
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub ht0, Real.rpow_one]
      exact div_le_div_of_nonneg_left (by positivity) ht0 (by linarith)

/-- The Beta integral `∫₀^∞ t^{-α} (t+x)^{-s-1} dt` for real `x > 0`. -/
private lemma integral_rpow_neg_div_add_pow_ofReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (s : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), ((t ^ (-α) : ℝ) : ℂ) * (((t : ℂ) + x) ^ (s + 1))⁻¹ =
      Complex.Gamma (1 - α) * Complex.Gamma (s + α) / Complex.Gamma (s + 1) *
        (x : ℂ) ^ (-((s : ℂ) + α)) := by
  have h := integral_rpow_div_add_cpow hx (α := 1 - α) (β := s + α) (by simp; linarith)
    (by simp; positivity)
  rw [show (1 - (α : ℂ)) + ((s : ℂ) + α) = ((s + 1 : ℕ) : ℂ) by push_cast; ring] at h
  rw [show (((s + 1 : ℕ) : ℂ)) = (s : ℂ) + 1 by push_cast; ring, Complex.cpow_neg] at *
  rw [← div_eq_mul_inv, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [show (1 - (α : ℂ)) - 1 = ((-α : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow ht.le,
    show (s : ℂ) + 1 = ((s + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast,
    add_comm (x : ℂ), div_eq_mul_inv]

/-- The Beta integral `∫₀^∞ t^{-α} (t+z)^{-s-1} dt = Γ(1-α)Γ(s+α)/s! · z^{-s-α}` on the slit
plane, by analytic continuation from `z > 0`. -/
private lemma integral_rpow_neg_div_add_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∫ t in Ioi (0 : ℝ), ((t ^ (-α) : ℝ) : ℂ) * (((t : ℂ) + z) ^ (s + 1))⁻¹ =
      Complex.Gamma (1 - α) * Complex.Gamma (s + α) / Complex.Gamma (s + 1) *
        z ^ (-((s : ℂ) + α)) := by
  set F : ℂ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), ((t ^ (-α) : ℝ) : ℂ) *
    (((t : ℂ) + z) ^ (s + 1))⁻¹
  set G : ℂ → ℂ := fun z => Complex.Gamma (1 - α) * Complex.Gamma (s + α) /
    Complex.Gamma (s + 1) * z ^ (-((s : ℂ) + α))
  have hne : ∀ y ∈ Complex.slitPlane, ∀ t : ℝ, 0 ≤ t → (t : ℂ) + y ≠ 0 := fun y hy t ht =>
    Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hy ht)
  have hF : DifferentiableOn ℂ F Complex.slitPlane := by
    refine Complex.differentiableOn_integral_Ioi_of_locally_dominated
      Complex.isOpen_slitPlane 0 (fun y hy => ?_) ?_ (fun y hy => ?_)
    · exact (by fun_prop : Measurable fun t : ℝ => ((t ^ (-α) : ℝ) : ℂ) *
        (((t : ℂ) + y) ^ (s + 1))⁻¹).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht y hy => ?_)
      exact (((differentiableAt_const _).mul ((by fun_prop : DifferentiableAt ℂ
        (fun y : ℂ => ((t : ℂ) + y) ^ (s + 1)) y).inv
        (pow_ne_zero _ (hne y hy t (le_of_lt ht))))).differentiableWithinAt)
    · obtain ⟨κ, hκ, hκt'⟩ := DLMF.Gamma.exists_mul_one_add_le_norm_add hy
      have hκt : ∀ t : ℝ, 0 ≤ t → κ * (1 + t) ≤ ‖(t : ℂ) + y‖ := fun t ht => by
        rw [add_comm (t : ℂ)]; exact hκt' t ht
      refine ⟨Metric.ball y (κ / 2), Metric.ball_mem_nhds _ (by positivity),
        fun t => (2 / κ) ^ (s + 1) * (t ^ (-α) / (1 + t)),
        (integrableOn_rpow_neg_div_one_add hα0 hα1).const_mul _, ?_⟩
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
        fun t (ht : 0 < t) w hw => ?_)
      have hw' : ‖w - y‖ < κ / 2 := by simpa [dist_eq_norm] using hw
      have hlow : κ / 2 * (1 + t) ≤ ‖(t : ℂ) + w‖ := by
        have h1 := hκt t ht.le
        have h2 : ‖(t : ℂ) + y‖ ≤ ‖(t : ℂ) + w‖ + ‖w - y‖ := by
          calc ‖(t : ℂ) + y‖ = ‖((t : ℂ) + w) - (w - y)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        nlinarith
      have hpos : 0 < κ / 2 * (1 + t) := by positivity
      have htp := Real.rpow_pos_of_pos ht (-α)
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg htp.le]
      have hp : (κ / 2 * (1 + t)) ^ (s + 1) ≤ ‖(t : ℂ) + w‖ ^ (s + 1) :=
        pow_le_pow_left₀ hpos.le hlow _
      have hq : (1 + t) ≤ (1 + t) ^ (s + 1) := le_self_pow₀ (by linarith) (by omega)
      calc t ^ (-α) * (‖(t : ℂ) + w‖ ^ (s + 1))⁻¹
          ≤ t ^ (-α) * ((κ / 2 * (1 + t)) ^ (s + 1))⁻¹ := by
            gcongr
        _ = (2 / κ) ^ (s + 1) * (t ^ (-α) / (1 + t) ^ (s + 1)) := by
            rw [mul_pow, mul_inv, div_pow, div_pow]; field_simp
        _ ≤ (2 / κ) ^ (s + 1) * (t ^ (-α) / (1 + t)) := by
            gcongr
  have hG : DifferentiableOn ℂ G Complex.slitPlane := fun y hy =>
    ((differentiableAt_const _).mul (differentiableAt_id.cpow_const hy)).differentiableWithinAt
  have hpre : IsPreconnected Complex.slitPlane :=
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
  have heq := (hF.analyticOnNhd Complex.isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd Complex.isOpen_slitPlane) hpre Complex.one_mem_slitPlane ?_
  · exact heq hz
  · have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      simpa using hx.ne'
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    exact integral_rpow_neg_div_add_pow_ofReal hα0 hα1 s (by linarith)

/-- The real ascending Pochhammer polynomial at a real point, cast to `ℂ`. -/
private lemma ofReal_eval_ascPochhammer (s : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ s).eval x : ℝ) : ℂ) = (ascPochhammer ℂ s).eval (x : ℂ) := by
  induction s with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

/-- DLMF 2.6.23: for `0 < α < 1`, `z ∉ (-∞, 0]` and `s = 0, 1, 2, …`,
`lim_{ε → 0+} ⟨t^{-s-α}, φ_ε⟩ = π/sin(πα) · (-1)^s / z^{s+α}` (principal power). -/
@[dlmf 2.6.E23]
theorem tendsto_powPairing_stieltjesTestFunction {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (s : ℕ) :
    Tendsto (fun ε : ℝ => powPairing α s (stieltjesTestFunction ε z)) (𝓝[>] 0)
      (𝓝 (π / Real.sin (π * α) * (-1 : ℂ) ^ s / z ^ ((s : ℂ) + α))) := by
  obtain ⟨κ, hκ, hκt'⟩ := DLMF.Gamma.exists_mul_one_add_le_norm_add hz
  have hκt : ∀ t : ℝ, 0 ≤ t → κ * (1 + t) ≤ ‖(t : ℂ) + z‖ := fun t ht => by
    rw [add_comm (t : ℂ)]; exact hκt' t ht
  have hne : ∀ t : ℝ, 0 ≤ t → (t : ℂ) + z ≠ 0 := fun t ht =>
    Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz ht)
  set D : ℝ → ℝ → ℂ := fun ε t => ∑ i ∈ range (s + 1),
    (s.choose i : ℂ) * ((-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)) *
      ((-1) ^ (s - i) * ((s - i)! : ℂ) * (((t : ℂ) + z) ^ (s - i + 1))⁻¹) with hD
  have hform : ∀ ε : ℝ, ∀ t : ℝ, 0 ≤ t → iteratedDeriv s (stieltjesTestFunction ε z) t = D ε t := by
    intro ε t ht
    rw [iteratedDeriv_stieltjesTestFunction ε s (hne t ht)]
    refine sum_congr rfl fun i _ => ?_
    rw [show (-1 - ((s - i : ℕ) : ℤ)) = -((s - i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
  set A : ℂ := (((ascPochhammer ℝ s).eval α : ℝ) : ℂ)
  have hpair : ∀ ε : ℝ, powPairing α s (stieltjesTestFunction ε z) =
      A⁻¹ * ∫ t in Ioi (0 : ℝ), ((t ^ (-α) : ℝ) : ℂ) * D ε t := by
    intro ε
    unfold powPairing
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by rw [hform ε t ht.le]
  simp_rw [hpair]
  set L : ℝ → ℂ := fun t => (-1) ^ s * (s ! : ℂ) * (((t : ℂ) + z) ^ (s + 1))⁻¹
  have hD0 : ∀ t : ℝ, D 0 t = L t := by
    intro t
    simp only [hD, L]
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
    · intro h; simp at h
  set K : ℝ := ∑ i ∈ range (s + 1), (s.choose i : ℝ) * (s - i)! * (1 / κ) ^ (s - i)
  have hlim : Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), ((t ^ (-α) : ℝ) : ℂ) * D ε t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), ((t ^ (-α) : ℝ) : ℂ) * L t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => K / κ * (t ^ (-α) / (1 + t))) ?_ ?_
      ((integrableOn_rpow_neg_div_one_add hα0 hα1).const_mul _) ?_
    · exact Eventually.of_forall fun ε => (by fun_prop : Measurable fun t : ℝ =>
        ((t ^ (-α) : ℝ) : ℂ) * D ε t).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
        fun t (ht : 0 < t) => ?_)
      have htz := hκt t ht.le
      have hκ1 : κ ≤ ‖(t : ℂ) + z‖ := le_trans (by nlinarith) htz
      have hn0 : 0 < ‖(t : ℂ) + z‖ := hκ.trans_le hκ1
      have htp := Real.rpow_pos_of_pos ht (-α)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htp.le]
      have hDb : ‖D ε t‖ ≤ K / κ / (1 + t) := by
        refine (norm_sum_le _ _).trans ?_
        rw [show K / κ / (1 + t) = ∑ i ∈ range (s + 1),
            (s.choose i : ℝ) * (s - i)! * (1 / κ) ^ (s - i) / κ / (1 + t) by
          simp only [K, sum_div]]
        refine sum_le_sum fun i _ => ?_
        have he : ‖Complex.exp (-(ε : ℂ) * t)‖ ≤ 1 := by
          rw [Complex.norm_exp]
          simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero, Real.exp_le_one_iff, Left.neg_nonpos_iff]
          exact mul_nonneg hε.1.le ht.le
        have hεi : ‖(-(ε : ℂ)) ^ i‖ ≤ 1 := by
          rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact pow_le_one₀ hε.1.le hε.2
        have hpow : κ ^ (s - i) * ‖(t : ℂ) + z‖ ≤ ‖(t : ℂ) + z‖ ^ (s - i + 1) := by
          rw [pow_succ]
          gcongr
        have hm : ‖(((t : ℂ) + z) ^ (s - i + 1))⁻¹‖ ≤ (1 / κ) ^ (s - i) / κ / (1 + t) := by
          rw [norm_inv, norm_pow, show (1 / κ) ^ (s - i) / κ / (1 + t) =
            (κ ^ (s - i) * (κ * (1 + t)))⁻¹ by rw [one_div_pow]; field_simp]
          refine inv_anti₀ (by positivity) ?_
          calc κ ^ (s - i) * (κ * (1 + t)) ≤ κ ^ (s - i) * ‖(t : ℂ) + z‖ := by gcongr
            _ ≤ _ := hpow
        calc ‖(s.choose i : ℂ) * ((-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)) *
              ((-1) ^ (s - i) * ((s - i)! : ℂ) * (((t : ℂ) + z) ^ (s - i + 1))⁻¹)‖
            = (s.choose i : ℝ) * (‖(-(ε : ℂ)) ^ i‖ * ‖Complex.exp (-(ε : ℂ) * t)‖) *
              ((s - i)! * ‖(((t : ℂ) + z) ^ (s - i + 1))⁻¹‖) := by
              simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                Complex.norm_natCast]
          _ ≤ (s.choose i : ℝ) * (1 * 1) * ((s - i)! * ((1 / κ) ^ (s - i) / κ / (1 + t))) := by
              gcongr
          _ = _ := by ring
      calc t ^ (-α) * ‖D ε t‖ ≤ t ^ (-α) * (K / κ / (1 + t)) := by gcongr
        _ = _ := by ring
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
        fun t (ht : 0 < t) => ?_)
      rw [← hD0]
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine Continuous.tendsto' ?_ 0 _ rfl
      fun_prop
  have hint : ∫ t in Ioi (0 : ℝ), ((t ^ (-α) : ℝ) : ℂ) * L t =
      (-1) ^ s * (s ! : ℂ) * ∫ t in Ioi (0 : ℝ), ((t ^ (-α) : ℝ) : ℂ) *
        (((t : ℂ) + z) ^ (s + 1))⁻¹ := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [L]; ring
  rw [hint, integral_rpow_neg_div_add_pow hα0 hα1 s hz] at hlim
  convert hlim.const_mul A⁻¹ using 2
  have hαne : ∀ k : ℕ, (α : ℂ) ≠ -k := fun k h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hGα : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hαne
  have hA : A * Complex.Gamma α = Complex.Gamma (s + α) := by
    have h := Complex.Gamma_add_nat_div_Gamma_eq (n := s) (α : ℂ) hαne
    simp only [A, ofReal_eval_ascPochhammer, ← h, add_comm (α : ℂ)]
    field_simp
  have hA0 : A ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hA
    exact Complex.Gamma_ne_zero_of_re_pos (s := (s : ℂ) + α) (by simp; positivity) hA.symm
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (α : ℂ)
  have hsin : ((Real.sin (π * α) : ℝ) : ℂ) = Complex.sin (π * α) := by push_cast; ring_nf
  have hzp : z ^ ((s : ℂ) + α) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h; have := congrArg Complex.re h; simp at this
      linarith [(s.cast_nonneg : (0 : ℝ) ≤ s)])]
    exact Complex.slitPlane_ne_zero hz
  have hfact : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)
  rw [Complex.Gamma_nat_eq_factorial, Complex.cpow_neg, ← hA, hsin, ← hrefl]
  field_simp

/-- The primitive `t log t/(z(t+z)) - log(t+z)/z` tends to `0` at infinity. -/
private lemma tendsto_logPrimitive_atTop {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Tendsto (fun t : ℝ => ((t * Real.log t : ℝ) : ℂ) / (z * ((t : ℂ) + z)) -
      Complex.log ((t : ℂ) + z) / z) atTop (𝓝 0) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hzt : Tendsto (fun t : ℝ => z / (t : ℂ)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => ((t : ℂ))⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero (𝕜 := ℝ))
      have := (Complex.continuous_ofReal.tendsto 0).comp h
      simpa [Function.comp_def] using this
    simpa [div_eq_mul_inv] using this.const_mul z
  have hlogt : Tendsto (fun t : ℝ => ((Real.log t / t : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have := (Complex.continuous_ofReal.tendsto 0).comp h
    simpa [Function.comp_def] using this
  have hlog1 : Tendsto (fun t : ℝ => Complex.log (1 + z / t)) atTop (𝓝 0) := by
    have hc : ContinuousAt Complex.log 1 :=
      continuousAt_clog Complex.one_mem_slitPlane
    have := hc.tendsto.comp (by simpa using hzt.const_add 1)
    simpa [Function.comp_def] using this
  have hlim : Tendsto (fun t : ℝ => (-(z * ((Real.log t / t : ℝ) : ℂ) / (1 + z / t)) -
      Complex.log (1 + z / t)) / z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 + z / (t : ℂ)) atTop (𝓝 1) := by
      simpa using hzt.const_add 1
    have := ((((hlogt.const_mul z).div h1 one_ne_zero).neg).sub hlog1).div_const z
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have htz : (t : ℂ) + z ≠ 0 :=
    Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz ht.le)
  have h1 : 1 + z / t ≠ 0 := by
    intro h; apply htz
    have : (t : ℂ) + z = t * (1 + z / t) := by field_simp
    rw [this, h, mul_zero]
  have hlog : Complex.log ((t : ℂ) + z) = (Real.log t : ℂ) + Complex.log (1 + z / t) := by
    have : (t : ℂ) + z = t * (1 + z / t) := by field_simp
    rw [this, Complex.log_ofReal_mul ht h1]
  rw [hlog]
  have h1' : (1 + z / t) = ((t : ℂ) + z) / t := by field_simp
  rw [h1']
  push_cast
  field_simp
  ring

/-- The absolute logarithm divided by `1+x²` is integrable on the positive half-line. -/
private lemma integrableOn_abs_log_div_one_add_sq :
    IntegrableOn (fun t : ℝ => |Real.log t| / (1 + t) ^ 2) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun t : ℝ => |Real.log t|) (Ioc 0 1) := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).norm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
      simpa using this
    refine hi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
      fun t ht => ?_))
    · exact (by fun_prop : Measurable fun t : ℝ => |Real.log t| / (1 + t) ^ 2).aestronglyMeasurable
    · have h1 : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith [ht.1])
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self (abs_nonneg _) h1
  · have hi := (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) one_pos).const_mul 2
    refine hi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun t (ht : 1 < t) => ?_))
    · exact (by fun_prop : Measurable fun t : ℝ => |Real.log t| / (1 + t) ^ 2).aestronglyMeasurable
    · have ht0 : 0 < t := by linarith
      have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
      have hl := Real.log_le_rpow_div ht0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg hl0]
      have hsq : t ^ (2 : ℝ) ≤ (1 + t) ^ 2 := by
        rw [Real.rpow_two]; nlinarith
      have hsplit : t ^ (-(3 / 2) : ℝ) = t ^ (1 / 2 : ℝ) / t ^ (2 : ℝ) := by
        rw [← Real.rpow_sub ht0]; norm_num
      rw [hsplit]
      calc Real.log t / (1 + t) ^ 2 ≤ (t ^ (1 / 2 : ℝ) / (1 / 2)) / t ^ (2 : ℝ) := by
            gcongr
        _ = _ := by ring

/-- A point of the slit plane stays at distance `≥ κ (1 + t)` from `-t`, `t ≥ 0`. -/
private lemma exists_mul_one_add_le_norm_ofReal_add {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ κ > 0, ∀ t : ℝ, 0 ≤ t → κ * (1 + t) ≤ ‖(t : ℂ) + z‖ := by
  obtain ⟨κ, hκ, hκt'⟩ := DLMF.Gamma.exists_mul_one_add_le_norm_add hz
  exact ⟨κ, hκ, fun t ht => by rw [add_comm (t : ℂ)]; exact hκt' t ht⟩

/-- `log t · (t+z)^{-m}` is integrable on `(0, ∞)` for `m ≥ 2`, `z` in the slit plane. -/
private lemma integrableOn_log_mul_inv_add_pow {z : ℂ} (hz : z ∈ Complex.slitPlane) {m : ℕ}
    (hm : 2 ≤ m) :
    IntegrableOn (fun t : ℝ => (Real.log t : ℂ) * (((t : ℂ) + z) ^ m)⁻¹) (Ioi 0) := by
  obtain ⟨κ, hκ, hκt⟩ := exists_mul_one_add_le_norm_ofReal_add hz
  refine (integrableOn_abs_log_div_one_add_sq.const_mul ((1 / κ) ^ m)).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_))
  · exact (by fun_prop : Measurable fun t : ℝ =>
      (Real.log t : ℂ) * (((t : ℂ) + z) ^ m)⁻¹).aestronglyMeasurable
  · have h1 := hκt t ht.le
    have hpos : 0 < κ * (1 + t) := by positivity
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hp : (κ * (1 + t)) ^ m ≤ ‖(t : ℂ) + z‖ ^ m := pow_le_pow_left₀ hpos.le h1 m
    have hq : (1 + t) ^ 2 ≤ (1 + t) ^ m := pow_le_pow_right₀ (by linarith) hm
    calc |Real.log t| * (‖(t : ℂ) + z‖ ^ m)⁻¹ ≤ |Real.log t| * ((κ * (1 + t)) ^ m)⁻¹ := by
          gcongr
      _ = (1 / κ) ^ m * (|Real.log t| / (1 + t) ^ m) := by
          rw [mul_pow, one_div_pow]; field_simp
      _ ≤ (1 / κ) ^ m * (|Real.log t| / (1 + t) ^ 2) := by gcongr

/-- `∫₀^∞ log t/(t+z)² dt = log z/z` on the slit plane. -/
private lemma integral_log_mul_inv_add_sq {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) * (((t : ℂ) + z) ^ 2)⁻¹ = Complex.log z / z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  set F : ℝ → ℂ := fun t => ((t * Real.log t : ℝ) : ℂ) / (z * ((t : ℂ) + z)) -
      Complex.log ((t : ℂ) + z) / z
  have hne : ∀ t : ℝ, 0 ≤ t → (t : ℂ) + z ≠ 0 := fun t ht =>
    Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz ht)
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ => ((t * Real.log t : ℝ) : ℂ)) 0 :=
      (Complex.continuous_ofReal.comp Real.continuous_mul_log).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => z * ((t : ℂ) + z)) 0 := by fun_prop
    have h3 : ContinuousAt (fun t : ℝ => Complex.log ((t : ℂ) + z)) 0 := by
      refine (continuousAt_clog ?_).comp (by fun_prop)
      simpa using hz
    exact (h1.div h2 (mul_ne_zero hz0 (by simpa using hne 0 le_rfl))).sub (h3.div_const z)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F
      ((Real.log t : ℂ) * (((t : ℂ) + z) ^ 2)⁻¹) t := by
    intro t (ht : 0 < t)
    have htz := hne t ht.le
    have h1 : HasDerivAt (fun t : ℝ => ((t * Real.log t : ℝ) : ℂ))
        ((Real.log t + 1 : ℝ) : ℂ) t := (Real.hasDerivAt_mul_log ht.ne').ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => z * ((t : ℂ) + z)) z t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).add_const z).const_mul z
      simpa using this
    have h3 : HasDerivAt (fun t : ℝ => Complex.log ((t : ℂ) + z)) (1 / ((t : ℂ) + z)) t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const z
      have h := this.clog_real (TauCeti.ofReal_add_mem_slitPlane hz ht.le)
      simpa using h
    have h4 := (h1.div h2 (mul_ne_zero hz0 htz)).sub (h3.div_const z)
    convert h4 using 1
    push_cast
    field_simp
    ring
  have hlim := tendsto_logPrimitive_atTop hz
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_log_mul_inv_add_pow hz le_rfl) hlim]
  simp [F]

/-- The parameter derivative of `∫₀^∞ log t (t+z)^{-s-2} dt`. -/
private lemma hasDerivAt_integral_log_mul_inv_add_pow {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (s : ℕ) :
    HasDerivAt (fun w => ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) * (((t : ℂ) + w) ^ (s + 2))⁻¹)
      (-((s : ℂ) + 2) * ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) * (((t : ℂ) + z) ^ (s + 3))⁻¹)
      z := by
  have hne : ∀ y ∈ Complex.slitPlane, ∀ t : ℝ, 0 ≤ t → (t : ℂ) + y ≠ 0 := fun y hy t ht =>
    Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hy ht)
  have h := Complex.hasDerivAt_integral_of_locally_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (Φ := fun w (t : ℝ) => (Real.log t : ℂ) * (((t : ℂ) + w) ^ (s + 2))⁻¹)
    Complex.isOpen_slitPlane (fun y hy => ?_) ?_ (fun y hy => ?_) hz
  · convert h using 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have htz := hne z hz t ht.le
    have hd : HasDerivAt (fun w : ℂ => (Real.log t : ℂ) * (((t : ℂ) + w) ^ (s + 2))⁻¹)
        ((Real.log t : ℂ) * (-(((s + 2 : ℕ) : ℂ) * ((t : ℂ) + z) ^ (s + 1)) /
          (((t : ℂ) + z) ^ (s + 2)) ^ 2)) z := by
      refine HasDerivAt.const_mul _ ?_
      have hp : HasDerivAt (fun w : ℂ => ((t : ℂ) + w) ^ (s + 2))
          (((s + 2 : ℕ) : ℂ) * ((t : ℂ) + z) ^ (s + 1)) z := by
        have := (hasDerivAt_pow (s + 2) ((t : ℂ) + z)).comp z
          ((hasDerivAt_id z).const_add (t : ℂ))
        exact this.congr_deriv (by rw [mul_one, show s + 2 - 1 = s + 1 by omega])
      exact hp.inv (pow_ne_zero _ htz)
    rw [hd.deriv]
    push_cast
    field_simp
    ring
  · exact (by fun_prop : Measurable fun t : ℝ => (Real.log t : ℂ) *
      (((t : ℂ) + y) ^ (s + 2))⁻¹).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht y hy => ?_)
    exact ((differentiableAt_const _).mul ((by fun_prop : DifferentiableAt ℂ
      (fun y : ℂ => ((t : ℂ) + y) ^ (s + 2)) y).inv
      (pow_ne_zero _ (hne y hy t (le_of_lt ht))))).differentiableWithinAt
  · obtain ⟨κ, hκ, hκt⟩ := exists_mul_one_add_le_norm_ofReal_add hy
    refine ⟨Metric.ball y (κ / 2), Metric.ball_mem_nhds _ (by positivity),
      fun t => (2 / κ) ^ (s + 2) * (|Real.log t| / (1 + t) ^ 2),
      integrableOn_abs_log_div_one_add_sq.const_mul _, ?_⟩
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun t (ht : 0 < t) w hw => ?_)
    have hw' : ‖w - y‖ < κ / 2 := by simpa [dist_eq_norm] using hw
    have hlow : κ / 2 * (1 + t) ≤ ‖(t : ℂ) + w‖ := by
      have h1 := hκt t ht.le
      have h2 : ‖(t : ℂ) + y‖ ≤ ‖(t : ℂ) + w‖ + ‖w - y‖ := by
        calc ‖(t : ℂ) + y‖ = ‖((t : ℂ) + w) - (w - y)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      nlinarith
    have hpos : 0 < κ / 2 * (1 + t) := by positivity
    simp only
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hp : (κ / 2 * (1 + t)) ^ (s + 2) ≤ ‖(t : ℂ) + w‖ ^ (s + 2) :=
      pow_le_pow_left₀ hpos.le hlow _
    have hq : (1 + t) ^ 2 ≤ (1 + t) ^ (s + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    calc |Real.log t| * (‖(t : ℂ) + w‖ ^ (s + 2))⁻¹
        ≤ |Real.log t| * ((κ / 2 * (1 + t)) ^ (s + 2))⁻¹ := by gcongr
      _ = (2 / κ) ^ (s + 2) * (|Real.log t| / (1 + t) ^ (s + 2)) := by
          rw [mul_pow, div_pow, div_pow]; field_simp
      _ ≤ (2 / κ) ^ (s + 2) * (|Real.log t| / (1 + t) ^ 2) := by gcongr

/-- The closed form of `∫₀^∞ log t (t+z)^{-s-2} dt`. -/
private noncomputable def logIntegralClosedForm (s : ℕ) (z : ℂ) : ℂ :=
  (z ^ (s + 1))⁻¹ * (Complex.log z - (harmonic s : ℂ)) / ((s : ℂ) + 1)

/-- The closed forms satisfy `Φ_s' = -(s+2) Φ_{s+1}`, as the integrals do. -/
private lemma hasDerivAt_logIntegralClosedForm {z : ℂ} (hz : z ∈ Complex.slitPlane) (s : ℕ) :
    HasDerivAt (logIntegralClosedForm s) (-((s : ℂ) + 2) * logIntegralClosedForm (s + 1) z) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hp : HasDerivAt (fun w : ℂ => w ^ (s + 1)) (((s + 1 : ℕ) : ℂ) * z ^ s) z := by
    simpa using hasDerivAt_pow (s + 1) z
  have h1 : HasDerivAt (fun w : ℂ => (w ^ (s + 1))⁻¹)
      (-(((s + 1 : ℕ) : ℂ) * z ^ s) / (z ^ (s + 1)) ^ 2) z := hp.inv (pow_ne_zero _ hz0)
  have h2 : HasDerivAt (fun w : ℂ => Complex.log w - (harmonic s : ℂ)) z⁻¹ z := by
    simpa using ((hasDerivAt_id z).clog hz).sub_const (harmonic s : ℂ)
  have h3 : HasDerivAt (fun w : ℂ => (w ^ (s + 1))⁻¹ * (Complex.log w - (harmonic s : ℂ)) /
      ((s : ℂ) + 1)) ((-(((s + 1 : ℕ) : ℂ) * z ^ s) / (z ^ (s + 1)) ^ 2 *
        (Complex.log z - (harmonic s : ℂ)) + (z ^ (s + 1))⁻¹ * z⁻¹) / ((s : ℂ) + 1)) z :=
    (h1.mul h2).div_const _
  unfold logIntegralClosedForm
  refine h3.congr_deriv ?_
  have hs1 : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  have hs2 : (s : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s + 1)
  rw [harmonic_succ]
  push_cast
  field_simp
  ring

/-- `∫₀^∞ log t (t+z)^{-s-2} dt = z^{-s-1}(log z - H_s)/(s+1)` on the slit plane. -/
private lemma integral_log_mul_inv_add_pow {z : ℂ} (hz : z ∈ Complex.slitPlane) (s : ℕ) :
    ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) * (((t : ℂ) + z) ^ (s + 2))⁻¹ =
      logIntegralClosedForm s z := by
  induction s generalizing z with
  | zero =>
    rw [integral_log_mul_inv_add_sq hz, logIntegralClosedForm]
    simp [div_eq_mul_inv, mul_comm]
  | succ s ih =>
    have hev : (fun w => ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) * (((t : ℂ) + w) ^ (s + 2))⁻¹)
        =ᶠ[𝓝 z] logIntegralClosedForm s :=
      Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hz) fun w hw => ih hw
    have h1 := (hasDerivAt_integral_log_mul_inv_add_pow hz s).congr_of_eventuallyEq hev.symm
    have h2 := hasDerivAt_logIntegralClosedForm hz s
    have heq := h1.unique h2
    have hs2 : -((s : ℂ) + 2) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast Nat.succ_ne_zero (s + 1))
    exact mul_left_cancel₀ hs2 heq

/-- `ε^i e^{-εt} ≤ 2/(1+t)` for `0 < ε ≤ 1`, `t ≥ 0`, `i ≥ 1`. -/
private lemma pow_mul_exp_neg_le {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 ≤ t) {i : ℕ}
    (hi : 1 ≤ i) : ε ^ i * Real.exp (-(ε * t)) ≤ 2 / (1 + t) := by
  have hεi : ε ^ i ≤ ε := by
    calc ε ^ i ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 hi
      _ = ε := pow_one ε
  have he := Real.add_one_le_exp (ε * t)
  have hpos := Real.exp_pos (ε * t)
  have hexp : Real.exp (-(ε * t)) = (Real.exp (ε * t))⁻¹ := Real.exp_neg _
  rw [le_div_iff₀ (by linarith), hexp]
  have h1 : ε ^ i * (Real.exp (ε * t))⁻¹ * (1 + t) ≤ ε * (Real.exp (ε * t))⁻¹ * (1 + t) := by
    gcongr
  refine h1.trans ?_
  rw [show ε * (Real.exp (ε * t))⁻¹ * (1 + t) = (ε + ε * t) / Real.exp (ε * t) by ring,
    div_le_iff₀ hpos]
  have : 1 ≤ Real.exp (ε * t) := by nlinarith [mul_nonneg hε0.le ht]
  nlinarith

/-- One term of the Leibniz expansion of `φ_ε^{(s+1)}` is `O(1/(1+t)²)` uniformly in
`0 < ε ≤ 1`. -/
private lemma norm_leibnizTerm_le {ε t κ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 ≤ t)
    (hκ : 0 < κ) {z : ℂ} (hκt : κ * (1 + t) ≤ ‖(t : ℂ) + z‖) {i m : ℕ} (hm : 1 ≤ m)
    (him : i = 0 → 2 ≤ m) :
    ‖(-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)‖ * ‖(((t : ℂ) + z) ^ m)⁻¹‖ ≤
      2 * (1 / κ) ^ m / (1 + t) ^ 2 := by
  have hpos : 0 < κ * (1 + t) := by positivity
  have hinv : ‖(((t : ℂ) + z) ^ m)⁻¹‖ ≤ (1 / κ) ^ m / (1 + t) ^ m := by
    rw [norm_inv, norm_pow, div_pow, one_pow, div_div, ← mul_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hκt m) |>.trans_eq (by simp)
  have hnorm : ‖(-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)‖ = ε ^ i * Real.exp (-(ε * t)) := by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε0.le,
      Complex.norm_exp]
    congr 2
    simp
  rw [hnorm]
  have h1t : 1 ≤ 1 + t := by linarith
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hm2 := him rfl
    have he : Real.exp (-(ε * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hq : (1 + t) ^ 2 ≤ (1 + t) ^ m := pow_le_pow_right₀ h1t hm2
    calc ε ^ 0 * Real.exp (-(ε * t)) * ‖(((t : ℂ) + z) ^ m)⁻¹‖
        ≤ 1 * ((1 / κ) ^ m / (1 + t) ^ m) := by
          rw [pow_zero, one_mul]; gcongr
      _ ≤ 1 * ((1 / κ) ^ m / (1 + t) ^ 2) := by gcongr
      _ ≤ _ := by
          rw [one_mul, mul_div_assoc]
          have : 0 ≤ (1 / κ) ^ m / (1 + t) ^ 2 := by positivity
          linarith
  · have he := pow_mul_exp_neg_le hε0 hε1 ht hi
    have hq : (1 + t) ^ 1 ≤ (1 + t) ^ m := pow_le_pow_right₀ h1t hm
    calc ε ^ i * Real.exp (-(ε * t)) * ‖(((t : ℂ) + z) ^ m)⁻¹‖
        ≤ 2 / (1 + t) * ((1 / κ) ^ m / (1 + t) ^ m) := by gcongr
      _ ≤ 2 / (1 + t) * ((1 / κ) ^ m / (1 + t) ^ 1) := by gcongr
      _ = _ := by field_simp

/-- DLMF 2.6.24: for `z ∉ (-∞, 0]` and `s = 0, 1, 2, …`,
`lim_{ε → 0+} ⟨t^{-s-1}, φ_ε⟩ = (-1)^{s+1} z^{-s-1} ∑_{k=1}^{s} 1/k + (-1)^s z^{-s-1} ln z`. -/
@[dlmf 2.6.E24]
theorem tendsto_logPowPairing_stieltjesTestFunction {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (s : ℕ) :
    Tendsto (fun ε : ℝ => logPowPairing s (stieltjesTestFunction ε z)) (𝓝[>] 0)
      (𝓝 ((-1 : ℂ) ^ (s + 1) / z ^ (s + 1) * (harmonic s : ℂ) +
        (-1 : ℂ) ^ s / z ^ (s + 1) * Complex.log z)) := by
  obtain ⟨κ, hκ, hκt⟩ := exists_mul_one_add_le_norm_ofReal_add hz
  have hne : ∀ t : ℝ, 0 ≤ t → (t : ℂ) + z ≠ 0 := fun t ht =>
    Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz ht)
  set n := s + 1 with hn
  set D : ℝ → ℝ → ℂ := fun ε t => ∑ i ∈ range (n + 1),
    (n.choose i : ℂ) * ((-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)) *
      ((-1) ^ (n - i) * ((n - i)! : ℂ) * (((t : ℂ) + z) ^ (n - i + 1))⁻¹) with hD
  have hform : ∀ ε : ℝ, ∀ t : ℝ, 0 ≤ t →
      iteratedDeriv n (stieltjesTestFunction ε z) t = D ε t := by
    intro ε t ht
    rw [iteratedDeriv_stieltjesTestFunction ε n (hne t ht)]
    refine sum_congr rfl fun i _ => ?_
    rw [show (-1 - ((n - i : ℕ) : ℤ)) = -((n - i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
  have hpair : ∀ ε : ℝ, logPowPairing s (stieltjesTestFunction ε z) =
      -((s ! : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) * D ε t) := by
    intro ε
    unfold logPowPairing
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by rw [hform ε t ht.le]
  simp_rw [hpair]
  set L : ℝ → ℂ := fun t => (-1) ^ n * (n ! : ℂ) * (((t : ℂ) + z) ^ (n + 1))⁻¹
  have hD0 : ∀ t : ℝ, D 0 t = L t := by
    intro t
    simp only [hD, L]
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
    · intro h; simp at h
  set K : ℝ := ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (n - i)! * (2 * (1 / κ) ^ (n - i + 1))
  have hlim : Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) * D ε t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) * L t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => K * (|Real.log t| / (1 + t) ^ 2)) ?_ ?_
      (integrableOn_abs_log_div_one_add_sq.const_mul _) ?_
    · exact Eventually.of_forall fun ε => (by fun_prop : Measurable fun t : ℝ =>
        (Real.log t : ℂ) * D ε t).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
        fun t (ht : 0 < t) => ?_)
      have htz := hκt t ht.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hDb : ‖D ε t‖ ≤ K / (1 + t) ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        rw [show K / (1 + t) ^ 2 = ∑ i ∈ range (n + 1),
            (n.choose i : ℝ) * (n - i)! * (2 * (1 / κ) ^ (n - i + 1) / (1 + t) ^ 2) by
          simp only [K, sum_div, mul_div_assoc]]
        refine sum_le_sum fun i hi => ?_
        have hb := norm_leibnizTerm_le hε.1 hε.2 ht.le hκ htz (i := i) (m := n - i + 1)
          le_add_self (fun h => by subst h; omega)
        calc ‖(n.choose i : ℂ) * ((-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)) *
              ((-1) ^ (n - i) * ((n - i)! : ℂ) * (((t : ℂ) + z) ^ (n - i + 1))⁻¹)‖
            = (n.choose i : ℝ) * (n - i)! * (‖(-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)‖ *
              ‖(((t : ℂ) + z) ^ (n - i + 1))⁻¹‖) := by
              simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                Complex.norm_natCast]
              ring
          _ ≤ _ := by gcongr
      calc |Real.log t| * ‖D ε t‖ ≤ |Real.log t| * (K / (1 + t) ^ 2) := by gcongr
        _ = _ := by ring
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
        fun t (ht : 0 < t) => ?_)
      rw [← hD0]
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine Continuous.tendsto' ?_ 0 _ rfl
      fun_prop
  have hint : ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) * L t =
      (-1) ^ n * (n ! : ℂ) * ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) *
        (((t : ℂ) + z) ^ (s + 2))⁻¹ := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [L, hn]; ring
  rw [hint, integral_log_mul_inv_add_pow hz s] at hlim
  convert (hlim.const_mul (s ! : ℂ)⁻¹).neg using 2
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hfact : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)
  have hs1 : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  simp only [logIntegralClosedForm, hn, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- DLMF 2.6.25: `lim_{ε → 0+} ⟨f, φ_ε⟩ = 𝒮f(z)` whenever `f(t)/(t+z)` is integrable on
`(0, ∞)` (dominated convergence). This is stronger than DLMF, which assumes `z ∈ ℂ \ (-∞, 0]`. -/
@[dlmf 2.6.E25]
theorem tendsto_functionPairing_stieltjesTestFunction' {f : ℝ → ℂ} {z : ℂ}
    (hf : IntegrableOn (fun t : ℝ => f t / ((t : ℂ) + z)) (Ioi 0)) :
    Tendsto (fun ε : ℝ => functionPairing f (stieltjesTestFunction ε z)) (𝓝[>] 0)
      (𝓝 (AlgebraicAnalytic.stieltjesTransform f z)) := by
  rw [stieltjesTransform_eq]
  unfold functionPairing stieltjesTestFunction
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t / ((t : ℂ) + z)‖)
    ?_ ?_ hf.norm ?_
  · refine Eventually.of_forall fun ε => ?_
    have hm : AEStronglyMeasurable (fun t : ℝ => Complex.exp (-(ε * t : ℂ)))
        (volume.restrict (Ioi 0)) := by fun_prop
    refine (hf.aestronglyMeasurable.mul hm).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.mul_apply]
    ring
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) => ?_)
    rw [mul_div_assoc', norm_div, norm_mul, norm_div]
    have he : ‖Complex.exp (-(ε * t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Real.exp_le_one_iff, Left.neg_nonpos_iff]
      positivity
    have : 0 ≤ ‖f t‖ / ‖(t : ℂ) + z‖ := by positivity
    calc ‖f t‖ * ‖Complex.exp (-(ε * t : ℂ))‖ / ‖(t : ℂ) + z‖
        = ‖f t‖ / ‖(t : ℂ) + z‖ * ‖Complex.exp (-(ε * t : ℂ))‖ := by ring
      _ ≤ ‖f t‖ / ‖(t : ℂ) + z‖ * 1 := by gcongr
      _ = _ := mul_one _
  · refine Eventually.of_forall fun t => ?_
    have hc : Continuous fun ε : ℝ => f t * (Complex.exp (-(ε * t : ℂ)) / ((t : ℂ) + z)) := by
      fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [mul_div_assoc', div_eq_mul_inv] using this

/-- DLMF 2.6.25: `lim_{ε → 0+} ⟨f, φ_ε⟩ = 𝒮f(z)` whenever `f(t)/(t+z)` is integrable on
`(0, ∞)` (dominated convergence). -/
@[dlmf 2.6.E25]
theorem tendsto_functionPairing_stieltjesTestFunction {f : ℝ → ℂ} {z : ℂ}
    (_hz : z ∈ Complex.slitPlane)
    (hf : IntegrableOn (fun t : ℝ => f t / ((t : ℂ) + z)) (Ioi 0)) :
    Tendsto (fun ε : ℝ => functionPairing f (stieltjesTestFunction ε z)) (𝓝[>] 0)
      (𝓝 (AlgebraicAnalytic.stieltjesTransform f z)) :=
  tendsto_functionPairing_stieltjesTestFunction' hf

/-! #### Proof of DLMF 2.6.26 -/

/-- A function integrable on every `(0, R]` is a.e. strongly measurable on `(0, ∞)`. -/
private lemma aestronglyMeasurable_Ioi_of_integrableOn_Ioc {f : ℝ → ℂ}
    (hloc : ∀ R : ℝ, 0 < R → IntegrableOn f (Ioc 0 R)) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have hU : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc 0 ((k : ℝ) + 1) := by
    ext t
    simp only [Set.mem_Ioi, mem_iUnion, Set.mem_Ioc]
    refine ⟨fun ht => ?_, fun ⟨k, hk⟩ => hk.1⟩
    obtain ⟨k, hk⟩ := exists_nat_ge t
    exact ⟨k, ht, by linarith⟩
  rw [hU, aestronglyMeasurable_iUnion_iff]
  exact fun k => (hloc _ (by positivity)).aestronglyMeasurable

/-- The remainder `f_n` is a.e. strongly measurable on `(0, ∞)`. -/
private lemma aestronglyMeasurable_stieltjesRemainder {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) (n : ℕ) :
    AEStronglyMeasurable (stieltjesRemainder f α a n) (volume.restrict (Ioi 0)) :=
  (aestronglyMeasurable_Ioi_of_integrableOn_Ioc hf.locallyIntegrable).sub
    (by fun_prop : Measurable fun t : ℝ =>
      ∑ s ∈ range n, a s * ((t ^ (-(s + α)) : ℝ) : ℂ)).aestronglyMeasurable

/-- The weighted remainder `τⁿ |f_n(τ)|/(1+τ)` is integrable on `(0, ∞)`. -/
private lemma integrableOn_pow_mul_norm_stieltjesRemainder {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) (n : ℕ) :
    IntegrableOn (fun τ : ℝ => τ ^ n * ‖stieltjesRemainder f α a n τ‖ / (1 + τ)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := (hf.expansion n).bound
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hC
  set T := max T₀ 1
  have hT1 : 1 ≤ T := le_max_right _ _
  have hgm : AEStronglyMeasurable
      (fun τ : ℝ => τ ^ n * ‖stieltjesRemainder f α a n τ‖ / (1 + τ)) (volume.restrict (Ioi 0)) :=
    (((continuous_pow n).aemeasurable.mul
      (aestronglyMeasurable_stieltjesRemainder hf n).norm.aemeasurable).div
      (continuous_const.add continuous_id).aemeasurable).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one.trans hT1)]
  refine IntegrableOn.union ?_ ?_
  · have hfT := hf.locallyIntegrable T (by linarith)
    have h1 : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖) (Ioc 0 T) :=
      IntegrableOn.continuousOn_mul_of_subset (continuous_pow n).continuousOn hfT.norm
        isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖ + ∑ s ∈ range n, ‖a s‖ * T ^ n)
        (Ioc 0 T) := h1.add (integrableOn_const (by simp))
    refine h2.mono' (hgm.mono_set Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ => ?_)
    have hτ0 := hτ.1
    have hden : 1 ≤ 1 + τ := by linarith
    rw [Real.norm_of_nonneg (by positivity), stieltjesRemainder_def]
    calc τ ^ n * ‖f τ - ∑ s ∈ range n, a s * ((τ ^ (-(s + α)) : ℝ) : ℂ)‖ / (1 + τ)
        ≤ τ ^ n * ‖f τ - ∑ s ∈ range n, a s * ((τ ^ (-(s + α)) : ℝ) : ℂ)‖ :=
          div_le_self (by positivity) hden
      _ ≤ τ ^ n * (‖f τ‖ + ∑ s ∈ range n, ‖a s‖ * τ ^ (-(s + α))) := by
          gcongr
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
          refine sum_le_sum fun s _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ τ ^ n * ‖f τ‖ + ∑ s ∈ range n, ‖a s‖ * T ^ n := by
          rw [mul_add, mul_sum]
          refine add_le_add le_rfl (sum_le_sum fun s hs => ?_)
          have hs' : (s : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hs
          have he0 : 0 ≤ (n : ℝ) - (s + α) := by linarith [hf.alpha_le_one]
          have heq : τ ^ n * (‖a s‖ * τ ^ (-(s + α))) = ‖a s‖ * τ ^ ((n : ℝ) - (s + α)) := by
            rw [Real.rpow_sub hτ0, Real.rpow_natCast, Real.rpow_neg hτ0.le]; ring
          rw [heq]
          gcongr
          calc τ ^ ((n : ℝ) - (s + α)) ≤ T ^ ((n : ℝ) - (s + α)) :=
                Real.rpow_le_rpow hτ0.le hτ.2 he0
            _ ≤ T ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [hf.alpha_pos])
            _ = T ^ n := Real.rpow_natCast T n
  · have hint : IntegrableOn (fun τ : ℝ => C * τ ^ (-α - 1)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hf.alpha_pos]) (by linarith)).const_mul C
    refine hint.mono' (hgm.mono_set (Ioi_subset_Ioi (by linarith))) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ => ?_)
    have hτ0 : 0 < τ := by linarith [show T < τ from hτ]
    have hb := hT₀ τ ((le_max_left _ _).trans (le_of_lt hτ))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hτ0.le _)] at hb
    rw [Real.norm_of_nonneg (by positivity)]
    calc τ ^ n * ‖stieltjesRemainder f α a n τ‖ / (1 + τ)
        ≤ τ ^ n * (C * τ ^ (-((n : ℝ) + α))) / τ := by
          have hb' : ‖stieltjesRemainder f α a n τ‖ ≤ C * τ ^ (-((n : ℝ) + α)) := hb
          have hm := mul_le_mul_of_nonneg_left hb' (pow_nonneg hτ0.le n)
          exact div_le_div₀ ((by positivity : (0 : ℝ) ≤ _).trans hm) hm hτ0 (by linarith)
      _ = C * τ ^ (-α - 1) := by
          rw [show -α - 1 = ((n : ℝ) + -((n : ℝ) + α)) - 1 by ring, Real.rpow_sub_one hτ0.ne',
            Real.rpow_add hτ0, Real.rpow_natCast]
          ring

/-- `∫₀^τ (τ-t)^m/(t+z)^{m+2} dt = τ^{m+1}/((m+1) z^{m+1} (τ+z))` for `z` in the slit plane. -/
private lemma integral_pow_sub_div_add_pow {z : ℂ} (hz : z ∈ Complex.slitPlane) (m : ℕ) {τ : ℝ}
    (hτ : 0 < τ) :
    ∫ t in Ioc 0 τ, (((τ - t) ^ m : ℝ) : ℂ) / ((t : ℂ) + z) ^ (m + 2) =
      (τ : ℂ) ^ (m + 1) / ((m + 1) * z ^ (m + 1) * ((τ : ℂ) + z)) := by
  have hne : ∀ t : ℝ, 0 ≤ t → (t : ℂ) + z ≠ 0 := fun t ht =>
    Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz ht)
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hτz := hne τ hτ.le
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  set F : ℝ → ℂ := fun t => -(((τ : ℂ) - t) ^ (m + 1) /
    (((m : ℂ) + 1) * ((τ : ℂ) + z) * ((t : ℂ) + z) ^ (m + 1))) with hF
  have hderiv : ∀ t ∈ uIcc 0 τ, HasDerivAt F ((((τ - t) ^ m : ℝ) : ℂ) / ((t : ℂ) + z) ^ (m + 2))
      t := by
    intro t ht
    rw [uIcc_of_le hτ.le] at ht
    have htz := hne t ht.1
    have h1 : HasDerivAt (fun t : ℝ => (τ : ℂ) - t) (-1) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_sub (τ : ℂ)
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) + z) 1 t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).add_const z
    have h3 := ((h1.pow (m + 1)).div (((h2.pow (m + 1)).const_mul (((m : ℂ) + 1) *
      ((τ : ℂ) + z)))) (mul_ne_zero (mul_ne_zero hm1 hτz) (pow_ne_zero _ htz))).neg
    convert h3 using 1
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => (((τ - t) ^ m : ℝ) : ℂ) / ((t : ℂ) + z) ^ (m + 2))
      (uIcc 0 τ) := by
    intro t ht
    rw [uIcc_of_le hτ.le] at ht
    exact ((by fun_prop : Continuous fun t : ℝ => (((τ - t) ^ m : ℝ) : ℂ)).continuousAt.div
      (by fun_prop) (pow_ne_zero _ (hne t ht.1))).continuousWithinAt
  rw [← intervalIntegral.integral_of_le hτ.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp only [hF, sub_self, Complex.ofReal_zero, zero_add]
  rw [zero_pow (Nat.succ_ne_zero m)]
  field_simp
  ring

/-- `(1+t)⁻²` is integrable on `(0, ∞)`. -/
private lemma integrableOn_inv_one_add_sq :
    IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Ioi 0) := by
  refine (integrableOn_add_rpow_Ioi_of_lt (a := -2) (m := 1) (by norm_num) (by norm_num)).congr_fun
    (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
  simp only
  rw [Real.rpow_neg (by linarith), Real.rpow_two, add_comm]

/-- `∫₀^τ (1+t)⁻² dt = τ/(1+τ)`. -/
private lemma integral_Ioo_inv_one_add_sq {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Ioo 0 τ, ((1 + t) ^ 2)⁻¹ = τ / (1 + τ) := by
  have hpos : ∀ t ∈ uIcc 0 τ, 0 < 1 + t := fun t ht => by
    rw [uIcc_of_le hτ.le] at ht; linarith [ht.1]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(1 + t)⁻¹)]
  · have : (1 + τ) ≠ 0 := by linarith
    field_simp
    ring
  · intro t ht
    have h1 := (((hasDerivAt_id t).const_add 1).inv (hpos t ht).ne').neg
    convert h1 using 1
    · ext; simp
    · simp only [id]; field_simp
  · exact (ContinuousOn.inv₀ (by fun_prop) fun t ht =>
      (pow_pos (hpos t ht) 2).ne').intervalIntegrable

/-- The real kernel `1_{t<τ} (τ-t)ᴺ |g(τ)| / (1+t)²` is integrable on `(0, ∞)²` when
`τ^{N+1} |g(τ)|/(1+τ)` is integrable on `(0, ∞)`. -/
private lemma integrable_tailKernel {g : ℝ → ℂ} (hg : StronglyMeasurable g) {N : ℕ}
    (hP : IntegrableOn (fun τ : ℝ => τ ^ (N + 1) * ‖g τ‖ / (1 + τ)) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ =>
        if p.1 < p.2 then (p.2 - p.1) ^ N * ‖g p.2‖ / (1 + p.1) ^ 2 else 0)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set K := fun p : ℝ × ℝ => if p.1 < p.2 then (p.2 - p.1) ^ N * ‖g p.2‖ / (1 + p.1) ^ 2 else 0
    with hK
  have hgm := hg.measurable
  have hKm : StronglyMeasurable K := by
    refine Measurable.stronglyMeasurable ?_
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
      measurable_const
  have hKle : ∀ t τ : ℝ, 0 < t → 0 < τ → ‖K (t, τ)‖ ≤
      (Iio τ).indicator (fun t => τ ^ N * ‖g τ‖ * ((1 + t) ^ 2)⁻¹) t := by
    intro t τ ht hτ
    simp only [hK]
    split_ifs with h
    · rw [indicator_of_mem (show t ∈ Iio τ from h), Real.norm_of_nonneg (by
        have : 0 ≤ τ - t := by linarith
        positivity), div_eq_mul_inv]
      gcongr
      linarith
    · simp only [norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hind : ∀ τ : ℝ, IntegrableOn
      ((Iio τ).indicator (fun t => τ ^ N * ‖g τ‖ * ((1 + t) ^ 2)⁻¹)) (Ioi 0) := fun τ =>
    (integrableOn_inv_one_add_sq.const_mul _).indicator measurableSet_Iio
  rw [integrable_prod_iff' hKm.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ (hτ : 0 < τ) => ?_)
    refine (hind τ).mono' (hKm.comp_measurable (measurable_id.prodMk measurable_const)
      |>.aestronglyMeasurable) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => hKle t τ ht hτ)
  · refine hP.mono' (hKm.norm.integral_prod_left').aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ (hτ : 0 < τ) => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ t in Ioi 0, ‖K (t, τ)‖
        ≤ ∫ t in Ioi 0, (Iio τ).indicator (fun t => τ ^ N * ‖g τ‖ * ((1 + t) ^ 2)⁻¹) t :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hind τ)
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
              hKle t τ ht hτ))
      _ = τ ^ (N + 1) * ‖g τ‖ / (1 + τ) := by
          rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
            integral_Ioo_inv_one_add_sq hτ]
          ring

/-- Fubini for the repeated tail integral (the display after DLMF 2.6.26):
`∫₀^∞ (∫_t^∞ (τ-t)ᴺ g(τ) dτ) (t+z)^{-N-2} dt = ∫₀^∞ g(τ) τ^{N+1}/((N+1) z^{N+1} (τ+z)) dτ`. -/
private lemma integral_tailIntegral_div_add_pow {g : ℝ → ℂ} (hg : StronglyMeasurable g) {N : ℕ}
    (hP : IntegrableOn (fun τ : ℝ => τ ^ (N + 1) * ‖g τ‖ / (1 + τ)) (Ioi 0))
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∫ t in Ioi (0 : ℝ), (∫ τ in Ioi t, (((τ - t) ^ N : ℝ) : ℂ) * g τ) / ((t : ℂ) + z) ^ (N + 2) =
      ∫ τ in Ioi (0 : ℝ),
        g τ * ((τ : ℂ) ^ (N + 1) / ((N + 1) * z ^ (N + 1) * ((τ : ℂ) + z))) := by
  obtain ⟨κ, hκ, hκt'⟩ := DLMF.Gamma.exists_mul_one_add_le_norm_add hz
  have hκt : ∀ t : ℝ, 0 ≤ t → κ * (1 + t) ≤ ‖(t : ℂ) + z‖ := fun t ht => by
    rw [add_comm (t : ℂ)]; exact hκt' t ht
  set H : ℝ × ℝ → ℂ := fun p => if p.1 < p.2 then
    (((p.2 - p.1) ^ N : ℝ) : ℂ) * g p.2 / ((p.1 : ℂ) + z) ^ (N + 2) else 0 with hH
  have hgm := hg.measurable
  have hHm : StronglyMeasurable H := by
    refine Measurable.stronglyMeasurable ?_
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
      measurable_const
  have hHi : Integrable H ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine ((integrable_tailKernel hg hP).const_mul ((1 / κ) ^ (N + 2))).mono'
      hHm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).2
      (Eventually.of_forall fun p hp => ?_)
    have ht : 0 < p.1 := hp.1
    simp only [hH]
    split_ifs with h
    · have hA : 0 ≤ (p.2 - p.1) ^ N * ‖g p.2‖ := by
        have : 0 ≤ p.2 - p.1 := by linarith
        positivity
      have h1 : κ ^ (N + 2) * (1 + p.1) ^ 2 ≤ ‖(p.1 : ℂ) + z‖ ^ (N + 2) := by
        calc κ ^ (N + 2) * (1 + p.1) ^ 2 ≤ κ ^ (N + 2) * (1 + p.1) ^ (N + 2) := by
              gcongr
              · linarith
              · omega
          _ = (κ * (1 + p.1)) ^ (N + 2) := by rw [mul_pow]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (hκt _ ht.le) _
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
      calc (p.2 - p.1) ^ N * ‖g p.2‖ / ‖(p.1 : ℂ) + z‖ ^ (N + 2)
          ≤ (p.2 - p.1) ^ N * ‖g p.2‖ / (κ ^ (N + 2) * (1 + p.1) ^ 2) :=
            div_le_div_of_nonneg_left hA (by positivity) h1
        _ = _ := by rw [div_pow, one_pow]; field_simp
    · simp
  have hswap : (∫ t in Ioi 0, ∫ τ in Ioi 0, H (t, τ)) = ∫ τ in Ioi 0, ∫ t in Ioi 0, H (t, τ) :=
    integral_integral_swap (f := fun t τ => H (t, τ)) hHi
  have hL : ∀ t ∈ Ioi (0 : ℝ), ∫ τ in Ioi 0, H (t, τ) =
      (∫ τ in Ioi t, (((τ - t) ^ N : ℝ) : ℂ) * g τ) / ((t : ℂ) + z) ^ (N + 2) := by
    intro t ht
    have : (fun τ => H (t, τ)) = (Ioi t).indicator
        (fun τ => (((τ - t) ^ N : ℝ) : ℂ) * g τ / ((t : ℂ) + z) ^ (N + 2)) := by
      funext τ; simp only [hH, indicator, Set.mem_Ioi]
    rw [this, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt ht)), integral_div]
  have hR : ∀ τ ∈ Ioi (0 : ℝ), ∫ t in Ioi 0, H (t, τ) =
      g τ * ((τ : ℂ) ^ (N + 1) / ((N + 1) * z ^ (N + 1) * ((τ : ℂ) + z))) := by
    intro τ hτ
    have : (fun t => H (t, τ)) = (Iio τ).indicator
        (fun t => g τ * ((((τ - t) ^ N : ℝ) : ℂ) / ((t : ℂ) + z) ^ (N + 2))) := by
      funext t; simp only [hH, indicator, Set.mem_Iio]; split_ifs <;> ring
    rw [this, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, integral_pow_sub_div_add_pow hz N hτ]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hL t ht).symm), hswap]
  exact setIntegral_congr_fun measurableSet_Ioi hR

/-- The tail integral `t ↦ ∫_t^∞ (τ-t)ᴺ g(τ) dτ` is strongly measurable. -/
private lemma stronglyMeasurable_tailIntegral {g : ℝ → ℂ} (hg : StronglyMeasurable g) (N : ℕ) :
    StronglyMeasurable fun t : ℝ => ∫ τ in Ioi t, (((τ - t) ^ N : ℝ) : ℂ) * g τ := by
  have hgm := hg.measurable
  have h : StronglyMeasurable (fun p : ℝ × ℝ =>
      if p.1 < p.2 then (((p.2 - p.1) ^ N : ℝ) : ℂ) * g p.2 else 0) :=
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
      measurable_const).stronglyMeasurable
  convert h.integral_prod_right' (ν := volume) using 1
  funext t
  rw [← integral_indicator measurableSet_Ioi]
  rfl

/-- The repeated tail integral is dominated by the kernel of `integrable_tailKernel`:
`|f_{N+1,N+1}(t)|/(1+t)² ≤ ∫₀^∞ 1_{t<τ} (τ-t)ᴺ |g(τ)|/(1+t)² dτ` for `t > 0`. -/
private lemma norm_repeatedTailIntegral_div_le (g : ℝ → ℂ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖repeatedTailIntegral (N + 1) g t‖ / (1 + t) ^ 2 ≤
      ∫ τ in Ioi 0, if t < τ then (τ - t) ^ N * ‖g τ‖ / (1 + t) ^ 2 else 0 := by
  have hK : (∫ τ in Ioi 0, if t < τ then (τ - t) ^ N * ‖g τ‖ / (1 + t) ^ 2 else 0) =
      (∫ τ in Ioi t, (τ - t) ^ N * ‖g τ‖) / (1 + t) ^ 2 := by
    have : (fun τ => if t < τ then (τ - t) ^ N * ‖g τ‖ / (1 + t) ^ 2 else 0) = (Ioi t).indicator
        (fun τ => (τ - t) ^ N * ‖g τ‖ / (1 + t) ^ 2) := by
      funext τ; simp only [indicator, Set.mem_Ioi]
    rw [this, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt ht)), integral_div]
  rw [hK]
  gcongr
  rw [repeatedTailIntegral_def, Nat.add_sub_cancel, norm_mul]
  have hc1 : ‖(-1 : ℂ) ^ (N + 1) / (N ! : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ (N ! : ℝ) := by exact_mod_cast Nat.factorial_pos N
    exact div_le_one_of_le₀ h1 (by positivity)
  set I := ∫ τ in Ioi t, (((τ - t) ^ N : ℝ) : ℂ) * g τ
  calc ‖(-1 : ℂ) ^ (N + 1) / (N ! : ℂ)‖ * ‖I‖ ≤ 1 * ‖I‖ := by gcongr
    _ = ‖I‖ := one_mul _
    _ ≤ ∫ τ in Ioi t, ‖(((τ - t) ^ N : ℝ) : ℂ) * g τ‖ := norm_integral_le_integral_norm _
    _ = ∫ τ in Ioi t, (τ - t) ^ N * ‖g τ‖ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : t < τ) => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by linarith) _)]

/-- The display after DLMF 2.6.26: interchanging the order of integration,
`(N+1)! ∫₀^∞ f_{N+1,N+1}(t)/(t+z)^{N+2} dt = R_{N+1}(z)`. -/
private lemma integral_repeatedTailIntegral_div_eq {g : ℝ → ℂ} (hg : StronglyMeasurable g)
    {N : ℕ} (hP : IntegrableOn (fun τ : ℝ => τ ^ (N + 1) * ‖g τ‖ / (1 + τ)) (Ioi 0))
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ((N + 1)! : ℂ) * ∫ t in Ioi (0 : ℝ),
        repeatedTailIntegral (N + 1) g t / ((t : ℂ) + z) ^ (N + 1 + 1) =
      stieltjesRemainderTerm g (N + 1) z := by
  set I : ℝ → ℂ := fun t => ∫ τ in Ioi t, (((τ - t) ^ N : ℝ) : ℂ) * g τ
  set c : ℂ := (-1 : ℂ) ^ (N + 1) / (N ! : ℂ) with hc
  have hrt : ∀ t, repeatedTailIntegral (N + 1) g t = c * I t := fun t => by
    rw [repeatedTailIntegral_def, Nat.add_sub_cancel]
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hfact : (N ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have h1 : ∫ t in Ioi (0 : ℝ), repeatedTailIntegral (N + 1) g t / ((t : ℂ) + z) ^ (N + 1 + 1) =
      c * ∫ t in Ioi (0 : ℝ), I t / ((t : ℂ) + z) ^ (N + 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [hrt]; ring
  have h2 : ∫ τ in Ioi (0 : ℝ),
      g τ * ((τ : ℂ) ^ (N + 1) / ((N + 1) * z ^ (N + 1) * ((τ : ℂ) + z))) =
      1 / ((N + 1) * z ^ (N + 1)) *
        ∫ τ in Ioi (0 : ℝ), ((τ ^ (N + 1) : ℝ) : ℂ) * g τ / ((τ : ℂ) + z) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [h1, integral_tailIntegral_div_add_pow hg hP hz, h2, stieltjesRemainderTerm_def, hc,
    Nat.factorial_succ]
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  push_cast
  field_simp

/-- The Leibniz expansion of `φ_ε^{(n)}(t)`, `n ≥ 1`, is `O(1/(1+t)²)` uniformly in
`0 < ε ≤ 1`. -/
private lemma norm_leibnizSum_le {z : ℂ} {κ ε t : ℝ} (hκ : 0 < κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ht : 0 ≤ t) (htz : κ * (1 + t) ≤ ‖(t : ℂ) + z‖) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ i ∈ range (n + 1), (n.choose i : ℂ) * ((-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)) *
        ((-1) ^ (n - i) * ((n - i)! : ℂ) * (((t : ℂ) + z) ^ (n - i + 1))⁻¹)‖ ≤
      (∑ i ∈ range (n + 1), (n.choose i : ℝ) * (n - i)! * (2 * (1 / κ) ^ (n - i + 1))) /
        (1 + t) ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  have hb := norm_leibnizTerm_le hε0 hε1 ht hκ htz (i := i) (m := n - i + 1)
    le_add_self (fun h => by subst h; omega)
  calc ‖(n.choose i : ℂ) * ((-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)) *
        ((-1) ^ (n - i) * ((n - i)! : ℂ) * (((t : ℂ) + z) ^ (n - i + 1))⁻¹)‖
      = (n.choose i : ℝ) * (n - i)! * (‖(-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)‖ *
        ‖(((t : ℂ) + z) ^ (n - i + 1))⁻¹‖) := by
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast]
        ring
    _ ≤ (n.choose i : ℝ) * (n - i)! * (2 * (1 / κ) ^ (n - i + 1) / (1 + t) ^ 2) := by gcongr
    _ = _ := by ring

/-- DLMF 2.6.26 for a strongly measurable remainder `g` with `τ^{N+1} |g(τ)|/(1+τ)`
integrable on `(0, ∞)`. -/
private lemma tendsto_remainderPairing_core {g : ℝ → ℂ} (hg : StronglyMeasurable g) {N : ℕ}
    (hP : IntegrableOn (fun τ : ℝ => τ ^ (N + 1) * ‖g τ‖ / (1 + τ)) (Ioi 0))
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Tendsto (fun ε : ℝ => remainderPairing (N + 1) g (stieltjesTestFunction ε z)) (𝓝[>] 0)
      (𝓝 (((N + 1)! : ℂ) * ∫ t in Ioi (0 : ℝ),
        repeatedTailIntegral (N + 1) g t / ((t : ℂ) + z) ^ (N + 1 + 1))) := by
  set I : ℝ → ℂ := fun t => ∫ τ in Ioi t, (((τ - t) ^ N : ℝ) : ℂ) * g τ
  set c : ℂ := (-1 : ℂ) ^ (N + 1) / (N ! : ℂ)
  have hrt : ∀ t, repeatedTailIntegral (N + 1) g t = c * I t := fun t => by
    rw [repeatedTailIntegral_def, Nat.add_sub_cancel]
  obtain ⟨κ, hκ, hκt'⟩ := DLMF.Gamma.exists_mul_one_add_le_norm_add hz
  have hκt : ∀ t : ℝ, 0 ≤ t → κ * (1 + t) ≤ ‖(t : ℂ) + z‖ := fun t ht => by
    rw [add_comm (t : ℂ)]; exact hκt' t ht
  have hne : ∀ t : ℝ, 0 ≤ t → (t : ℂ) + z ≠ 0 := fun t ht =>
    Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz ht)
  set n := N + 1
  set D : ℝ → ℝ → ℂ := fun ε t => ∑ i ∈ range (n + 1),
    (n.choose i : ℂ) * ((-(ε : ℂ)) ^ i * Complex.exp (-(ε : ℂ) * t)) *
      ((-1) ^ (n - i) * ((n - i)! : ℂ) * (((t : ℂ) + z) ^ (n - i + 1))⁻¹) with hD
  have hform : ∀ ε : ℝ, ∀ t : ℝ, 0 ≤ t →
      iteratedDeriv n (stieltjesTestFunction ε z) t = D ε t := by
    intro ε t ht
    rw [iteratedDeriv_stieltjesTestFunction ε n (hne t ht)]
    refine sum_congr rfl fun i _ => ?_
    rw [show (-1 - ((n - i : ℕ) : ℤ)) = -((n - i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
  have hpair : ∀ ε : ℝ, remainderPairing n g (stieltjesTestFunction ε z) =
      (-1) ^ n * ∫ t in Ioi (0 : ℝ), repeatedTailIntegral n g t * D ε t := by
    intro ε
    rw [remainderPairing_def]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by rw [hform ε t ht.le]
  simp_rw [hpair]
  set L : ℝ → ℂ := fun t => (-1) ^ n * (n ! : ℂ) * (((t : ℂ) + z) ^ (n + 1))⁻¹
  have hD0 : ∀ t : ℝ, D 0 t = L t := by
    intro t
    simp only [hD, L]
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
    · intro h; simp at h
  set K : ℝ := ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (n - i)! * (2 * (1 / κ) ^ (n - i + 1))
  have hDb : ∀ ε t : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ t → ‖D ε t‖ ≤ K / (1 + t) ^ 2 :=
    fun ε t hε0 hε1 ht => norm_leibnizSum_le hκ hε0 hε1 ht (hκt t ht) (Nat.le_add_left 1 N)
  -- the dominating function
  set Kern : ℝ × ℝ → ℝ := fun p =>
    if p.1 < p.2 then (p.2 - p.1) ^ N * ‖g p.2‖ / (1 + p.1) ^ 2 else 0
  have hKi := (integrable_tailKernel hg hP).integral_prod_left
  have hIm := stronglyMeasurable_tailIntegral hg N
  have hlim : Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), repeatedTailIntegral n g t * D ε t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), repeatedTailIntegral n g t * L t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => K * ∫ τ in Ioi 0, Kern (t, τ)) ?_ ?_ (hKi.const_mul K) ?_
    · refine Eventually.of_forall fun ε => ?_
      have hrtm : StronglyMeasurable (fun t => repeatedTailIntegral n g t) := by
        simp_rw [hrt]; exact stronglyMeasurable_const.mul hIm
      exact (hrtm.measurable.mul (by fun_prop : Measurable fun t : ℝ => D ε t))
        |>.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
        fun t (ht : 0 < t) => ?_)
      rw [norm_mul]
      calc ‖repeatedTailIntegral n g t‖ * ‖D ε t‖
          ≤ ‖repeatedTailIntegral n g t‖ * (K / (1 + t) ^ 2) := by
            gcongr; exact hDb ε t hε.1 hε.2 ht.le
        _ = K * (‖repeatedTailIntegral n g t‖ / (1 + t) ^ 2) := by ring
        _ ≤ _ := by
            gcongr
            exact norm_repeatedTailIntegral_div_le g N ht
    · refine Eventually.of_forall fun t => ?_
      rw [← hD0]
      refine tendsto_const_nhds.mul (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      refine Continuous.tendsto' ?_ 0 _ rfl
      fun_prop
  have hint : ∫ t in Ioi (0 : ℝ), repeatedTailIntegral n g t * L t =
      (-1) ^ n * (n ! : ℂ) * ∫ t in Ioi (0 : ℝ),
        repeatedTailIntegral n g t / ((t : ℂ) + z) ^ (n + 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp only [L]; rw [div_eq_mul_inv]; ring
  rw [hint] at hlim
  convert hlim.const_mul ((-1 : ℂ) ^ n) using 2
  have h11 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(n ! : ℂ) * ∫ t in Ioi (0 : ℝ),
    repeatedTailIntegral n g t / ((t : ℂ) + z) ^ (n + 1)) * h11

/-- DLMF 2.6.26 and the display following it: under the hypotheses of §2.6(ii),
`lim_{ε → 0+} ⟨f_n, φ_ε⟩ = n! ∫₀^∞ f_{n,n}(t)/(t+z)^{n+1} dt`, and interchanging the order of
integration this equals `(-1)ⁿ z⁻ⁿ ∫₀^∞ τⁿ f_n(τ)/(τ+z) dτ = R_n(z)` (2.6.30). -/
@[dlmf 2.6.E26]
theorem tendsto_remainderPairing_stieltjesTestFunction {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) {z : ℂ} (hz : z ∈ Complex.slitPlane) {n : ℕ}
    (hn : 1 ≤ n) :
    Tendsto (fun ε : ℝ => remainderPairing n (stieltjesRemainder f α a n)
        (stieltjesTestFunction ε z)) (𝓝[>] 0)
      (𝓝 ((n ! : ℂ) * ∫ t in Ioi (0 : ℝ),
        repeatedTailIntegral n (stieltjesRemainder f α a n) t / ((t : ℂ) + z) ^ (n + 1))) ∧
    (n ! : ℂ) * ∫ t in Ioi (0 : ℝ),
        repeatedTailIntegral n (stieltjesRemainder f α a n) t / ((t : ℂ) + z) ^ (n + 1) =
      stieltjesRemainderTerm (stieltjesRemainder f α a n) n z := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hm := aestronglyMeasurable_stieltjesRemainder hf (N + 1)
  set fn := stieltjesRemainder f α a (N + 1)
  have hfg : fn =ᵐ[volume.restrict (Ioi 0)] hm.mk fn := hm.ae_eq_mk
  have hP : IntegrableOn (fun τ : ℝ => τ ^ (N + 1) * ‖hm.mk fn τ‖ / (1 + τ)) (Ioi 0) := by
    refine (integrableOn_pow_mul_norm_stieltjesRemainder hf (N + 1)).congr_fun_ae ?_
    filter_upwards [hfg] with τ hτ
    rw [← hτ]
  have hRT : ∀ t : ℝ, 0 ≤ t →
      repeatedTailIntegral (N + 1) fn t = repeatedTailIntegral (N + 1) (hm.mk fn) t := by
    intro t ht
    simp only [repeatedTailIntegral_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ht) hfg] with τ hτ
    rw [hτ]
  have hpair : ∀ ε : ℝ, remainderPairing (N + 1) fn (stieltjesTestFunction ε z) =
      remainderPairing (N + 1) (hm.mk fn) (stieltjesTestFunction ε z) := by
    intro ε
    simp only [remainderPairing_def]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by rw [hRT t ht.le]
  have hint : ∫ t in Ioi (0 : ℝ), repeatedTailIntegral (N + 1) fn t / ((t : ℂ) + z) ^ (N + 1 + 1) =
      ∫ t in Ioi (0 : ℝ),
        repeatedTailIntegral (N + 1) (hm.mk fn) t / ((t : ℂ) + z) ^ (N + 1 + 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by rw [hRT t ht.le]
  have hterm : stieltjesRemainderTerm fn (N + 1) z =
      stieltjesRemainderTerm (hm.mk fn) (N + 1) z := by
    simp only [stieltjesRemainderTerm_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hfg] with τ hτ
    rw [hτ]
  simp_rw [hpair]
  rw [hint, hterm]
  exact ⟨tendsto_remainderPairing_core hm.stronglyMeasurable_mk hP hz,
    integral_repeatedTailIntegral_div_eq hm.stronglyMeasurable_mk hP hz⟩

/-- DLMF 2.6.27 (with 2.6.18 and 2.6.30): for `0 < α < 1`, `n ≥ 1` and `z ∉ (-∞, 0]`,
`𝒮f(z) = π/sin(πα) ∑_{s<n} (-1)^s a_s z^{-s-α} - ∑_{s=1}^{n} (s-1)! c_s z^{-s} + R_n(z)`,
an exact identity with the remainder `R_n(z) = (-1)ⁿ z⁻ⁿ ∫₀^∞ τⁿ f_n(τ)/(τ+z) dτ`. -/
@[dlmf 2.6.E27, dlmf 2.6.E30]
theorem stieltjesTransform_eq_of_lt_one {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) (hα : α < 1) {M : ℂ → ℂ} (hM : IsMellinContinuation f α M)
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AlgebraicAnalytic.stieltjesTransform f z =
      π / Real.sin (π * α) * ∑ s ∈ range n, (-1 : ℂ) ^ s * a s / z ^ ((s : ℂ) + α) -
        ∑ s ∈ Icc 1 n, ((s - 1)! : ℂ) * stieltjesDeltaCoeff M s / z ^ s +
        stieltjesRemainderTerm (stieltjesRemainder f α a n) n z := by
  sorry

/-- DLMF 2.6.28 (with 2.6.29 and 2.6.30): for `α = 1`, `n ≥ 1` and `z ∉ (-∞, 0]`,
`𝒮f(z) = ln z ∑_{s<n} (-1)^s a_s z^{-s-1} + ∑_{s<n} (-1)^s d̃_s z^{-s-1} + R_n(z)`. -/
@[dlmf 2.6.E28, dlmf 2.6.E29]
theorem stieltjesTransform_eq_of_eq_one {f : ℝ → ℂ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f 1 a) {M : ℂ → ℂ} (hM : IsMellinContinuation f 1 M)
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AlgebraicAnalytic.stieltjesTransform f z =
      Complex.log z * ∑ s ∈ range n, (-1 : ℂ) ^ s * a s / z ^ (s + 1) +
        ∑ s ∈ range n, (-1 : ℂ) ^ s * stieltjesLogCoeff M a s / z ^ (s + 1) +
        stieltjesRemainderTerm (stieltjesRemainder f 1 a n) n z := by
  sorry

end DLMF.AsymptoticApproximations
