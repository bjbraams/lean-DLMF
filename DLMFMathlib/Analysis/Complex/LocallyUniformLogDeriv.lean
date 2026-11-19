/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Contour.Argument.Principle
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Local uniform convergence of logarithmic derivatives

A locally uniform limit of holomorphic functions has locally uniformly convergent
logarithmic derivatives on any open set where the limit has no zeros. Mathlib supplies
local uniform convergence of the derivatives and inversion away from zero. The theorem
allows any index filter, including the trivial filter.

For a meromorphic germ of integer order, subtracting its logarithmic derivative's
simple-pole principal part and filling the center by the punctured limit gives an
analytic germ. This uses TauCeti's logarithmic-derivative splitting and its analytic
nonvanishing factor.
-/

public section
open Set Filter
open scoped Topology

/-- Logarithmic derivatives converge locally uniformly wherever the holomorphic limit
has no zeros. The index filter may be trivial. -/
theorem TendstoLocallyUniformlyOn.logDeriv {ι : Type*} {l : Filter ι}
    {U : Set ℂ} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f l U)
    (hhol : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hU : IsOpen U)
    (hf0 : ∀ z ∈ U, f z ≠ 0) :
    TendstoLocallyUniformlyOn (fun n z => logDeriv (F n) z)
      (fun z => logDeriv f z) l U := by
  rcases l.eq_or_neBot with rfl | hl
  · intro u _ x _
    exact ⟨Set.univ, Filter.univ_mem, by simp⟩
  have hf := hF.differentiableOn hhol hU
  have hdc : ContinuousOn (_root_.deriv f) U := by
    intro z hz
    exact ((hf.analyticOnNhd hU) z hz).deriv.continuousAt.continuousWithinAt
  have h := (hF.deriv hhol hU).div₀ hF hdc hf.continuousOn hf0
  simpa only [Pi.div_def, Function.comp_def, logDeriv_apply] using! h


/-- Subtracting the order's principal part from a logarithmic derivative gives an analytic germ;
filling the center by its punctured limit preserves that germ. -/
theorem MeromorphicAt.analyticAt_logDeriv_sub_principalPart_filled {f : ℂ → ℂ} {c : ℂ}
    {n : ℤ} (hf : MeromorphicAt f c) (hn : meromorphicOrderAt f c = (n : WithTop ℤ)) :
    AnalyticAt ℂ (fun z => if z = c then
        limUnder (𝓝[≠] c) (fun w => _root_.logDeriv f w - (n : ℂ) * (w - c)⁻¹)
      else _root_.logDeriv f z - (n : ℂ) * (z - c)⁻¹) c := by
  -- TauCeti supplies the principal part and the nonvanishing analytic local factor.
  obtain ⟨g, hg, hg0, he⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart hf hn
  have ha := TauCeti.Contour.analyticAt_logDeriv_of_analyticAt hg hg0
  have heq : (fun w => _root_.logDeriv f w - (n : ℂ) * (w - c)⁻¹) =ᶠ[𝓝[≠] c]
      _root_.logDeriv g := by
    filter_upwards [he] with z hz
    rw [hz]
    ring
  have ht : Tendsto (fun w => _root_.logDeriv f w - (n : ℂ) * (w - c)⁻¹)
      (𝓝[≠] c) (𝓝 (_root_.logDeriv g c)) :=
    (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  apply ha.congr
  filter_upwards [eventually_nhdsWithin_iff.mp heq] with z hz
  by_cases hzc : z = c
  · simp only [hzc, ↓reduceIte, ht.limUnder_eq]
  · simp only [hzc, ↓reduceIte]
    exact (hz hzc).symm
