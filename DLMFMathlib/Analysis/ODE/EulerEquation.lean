/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Singularities
public import DLMFMathlib.Analysis.ODE.Wronskian
import DLMFMathlib.Analysis.ODE.FundamentalPair
import DLMFMathlib.Analysis.ODE.FuchsianClassification
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Euler equations and elementary confluence examples

Kristensson, *Second Order Differential Equations*, §§4.1–4.2, pp. 43–48,
and Andrews, Askey and Roy, *Special Functions*, Appendix F, pp. 640–642.
Principal powers and logarithms are restricted to the slit plane. Exponentials
of an inverse coordinate are single-valued on the punctured plane.
The elementary solution identities use Mathlib's derivative rules for principal powers,
logarithms and exponentials. The solution-basis results use analytic ODE uniqueness
and a nonzero Wronskian to obtain constant coordinates.
Möbius-coordinate branches use Mathlib's quotient and chain rules for analytic logarithms;
the elementary functions and their logarithmic companions give both solution bases.
Coalescing coefficients are handled by locally uniform rational limits; weighted pole
obstructions classify the inverse-coordinate irregular examples.
-/

@[expose] public section

open Complex Filter Set
open scoped Topology ContDiff

noncomputable section

namespace Complex

/-- The derivative of a principal power has the expected second derivative on the slit plane. -/
theorem hasDerivAt_deriv_cpow_const (α : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (deriv (fun w : ℂ => w ^ α))
      (α * (α - 1) * z ^ (α - 1 - 1)) z := by
  have heq : deriv (fun w : ℂ => w ^ α) =ᶠ[𝓝 z]
      (fun w => α * w ^ (α - 1)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact deriv_cpow_const hw
  have h := (hasStrictDerivAt_cpow_const (c := α - 1) hz).hasDerivAt.const_mul α
  simpa only [mul_assoc] using h.congr_of_eventuallyEq heq

/-- The derivative of a principal power multiplied by its principal logarithm. -/
theorem hasDerivAt_cpow_mul_log (α : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => w ^ α * log w)
      ((α * log z + 1) * z ^ (α - 1)) z := by
  convert ((hasStrictDerivAt_cpow_const hz).hasDerivAt.mul (hasDerivAt_log hz)) using 1
  rw [cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one]
  field_simp [slitPlane_ne_zero hz]

/-- The second derivative of a principal power multiplied by its principal logarithm. -/
theorem hasDerivAt_deriv_cpow_mul_log (α : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (deriv (fun w : ℂ => w ^ α * log w))
      (α * z⁻¹ * z ^ (α - 1) +
        (α * log z + 1) * ((α - 1) * z ^ (α - 1 - 1))) z := by
  have heq : deriv (fun w : ℂ => w ^ α * log w) =ᶠ[𝓝 z]
      (fun w => (α * log w + 1) * w ^ (α - 1)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_cpow_mul_log α hw).deriv
  exact (((hasDerivAt_log hz).const_mul α).add_const 1 |>.mul
    (hasStrictDerivAt_cpow_const hz).hasDerivAt).congr_of_eventuallyEq heq

/-- Kristensson, §4.2.1, p. 45, and AAR, Appendix F: a principal power solves
the Euler equation whose two indicial roots are `α,β`. -/
theorem euler_equation_cpow (α β : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (fun w : ℂ => w ^ α)) z +
      (1 - α - β) * z * deriv (fun w : ℂ => w ^ α) z + α * β * z ^ α = 0 := by
  rw [(hasDerivAt_deriv_cpow_const α hz).deriv, deriv_cpow_const hz]
  simp only [cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one]
  field_simp [slitPlane_ne_zero hz]
  ring

/-- Kristensson, §4.2.1, p. 45, and AAR, Appendix F: a repeated indicial root
has the logarithmic second Euler solution. -/
theorem euler_equation_cpow_mul_log (α : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (fun w : ℂ => w ^ α * log w)) z +
      (1 - 2 * α) * z * deriv (fun w : ℂ => w ^ α * log w) z +
        α ^ 2 * (z ^ α * log z) = 0 := by
  rw [(hasDerivAt_deriv_cpow_mul_log α hz).deriv,
    (hasDerivAt_cpow_mul_log α hz).deriv]
  simp only [cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one]
  field_simp [slitPlane_ne_zero hz]
  ring

/-- Kristensson, §4.2.1, p. 45: the Wronskian of the distinct-power Euler basis. -/
theorem wronskian_cpow (α β : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ α * deriv (fun w : ℂ => w ^ β) z -
      deriv (fun w : ℂ => w ^ α) z * z ^ β = (β - α) * z ^ (α + β - 1) := by
  rw [deriv_cpow_const hz, deriv_cpow_const hz,
    cpow_sub _ _ (slitPlane_ne_zero hz), cpow_sub _ _ (slitPlane_ne_zero hz),
    cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one,
    cpow_add _ _ (slitPlane_ne_zero hz)]
  ring

/-- Kristensson, §4.2.1, p. 45: the Wronskian of the repeated-root Euler basis. -/
theorem wronskian_cpow_mul_log (α : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ α * deriv (fun w : ℂ => w ^ α * log w) z -
      deriv (fun w : ℂ => w ^ α) z * (z ^ α * log z) = z ^ (2 * α - 1) := by
  rw [(hasDerivAt_cpow_mul_log α hz).deriv, deriv_cpow_const hz,
    cpow_sub _ _ (slitPlane_ne_zero hz),
    cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one]
  rw [show 2 * α = α + α by ring, cpow_add _ _ (slitPlane_ne_zero hz)]
  ring

/-- An analytic Euler fundamental pair with nonzero Wronskian at one point gives
unique coordinates for every analytic solution on a preconnected ordinary domain. -/
theorem existsUnique_euler_linear_combination_of_wronskian_ne_zero {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) {α β : ℂ} {f g y : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hy : AnalyticOnNhd ℂ y U) (hne : ∀ z ∈ U, z ≠ 0)
    (hfeq : ∀ z ∈ U, z ^ 2 * deriv (deriv f) z +
      (1 - α - β) * z * deriv f z + α * β * f z = 0)
    (hgeq : ∀ z ∈ U, z ^ 2 * deriv (deriv g) z +
      (1 - α - β) * z * deriv g z + α * β * g z = 0)
    (hyeq : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z +
      (1 - α - β) * z * deriv y z + α * β * y z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hW : ODE.wronskian f g z₀ ≠ 0) :
    ∃! c : ℂ × ℂ, ∀ z ∈ U, y z = c.1 * f z + c.2 * g z := by
  have hnorm {v : ℂ → ℂ} (hv : ∀ z ∈ U, z ^ 2 * deriv (deriv v) z +
      (1 - α - β) * z * deriv v z + α * β * v z = 0) {z : ℂ} (hz : z ∈ U) :
      deriv (deriv v) z = (-(1 - α - β) / z) * deriv v z +
        (-(α * β) / z ^ 2) * v z := by
    field_simp [hne z hz]
    linear_combination hv z hz
  refine ODE.existsUnique_linearCombination_of_analytic_of_wronskian_ne_zero
    hU hconn hf hg hy hz₀ ?_ ?_
    (fun z hz => hnorm hfeq hz) (fun z hz => hnorm hgeq hz)
    (fun z hz => hnorm hyeq hz) hW
  · fun_prop (disch := exact hne z₀ hz₀)
  · fun_prop (disch := exact pow_ne_zero 2 (hne z₀ hz₀))

/-- Kristensson, §4.2.1, and AAR, Appendix F: distinct powers span the analytic
solutions of the Euler equation on a connected principal-branch domain. -/
theorem exists_euler_solution_eq_cpow_linear_combination {D : Set ℂ}
    {u : ℂ → ℂ} {α β : ℂ} (hD : IsOpen D) (hconn : IsPreconnected D)
    (hne : D.Nonempty) (hslit : D ⊆ slitPlane) (hαβ : α ≠ β)
    (hu : AnalyticOnNhd ℂ u D)
    (hode : ∀ z ∈ D, z ^ 2 * deriv (deriv u) z +
      (1 - α - β) * z * deriv u z + α * β * u z = 0) :
    ∃ A B : ℂ, ∀ z ∈ D, u z = A * z ^ α + B * z ^ β := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hf (c : ℂ) : AnalyticOnNhd ℂ (fun z => z ^ c) D :=
    fun z hz => analyticAt_id.cpow analyticAt_const (hslit hz)
  have hg : ∀ z ∈ D, z ^ 2 * deriv (deriv (fun w : ℂ => w ^ β)) z +
      (1 - α - β) * z * deriv (fun w : ℂ => w ^ β) z + α * β * z ^ β = 0 := by
    intro z hz
    have h := euler_equation_cpow β α (hslit hz)
    convert h using 1; ring
  have hW : ODE.wronskian (fun z : ℂ => z ^ α) (fun z : ℂ => z ^ β) z₀ ≠ 0 := by
    rw [ODE.wronskian, mul_comm (z₀ ^ β), wronskian_cpow α β (hslit hz₀)]
    exact mul_ne_zero (sub_ne_zero.mpr hαβ.symm)
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hslit hz₀))))
  obtain ⟨c, hc, -⟩ := existsUnique_euler_linear_combination_of_wronskian_ne_zero
    hD hconn (hf α) (hf β) hu
    (fun z hz => slitPlane_ne_zero (hslit hz))
    (fun z hz => euler_equation_cpow α β (hslit hz)) hg hode hz₀ hW
  exact ⟨c.1, c.2, hc⟩

/-- Kristensson, §4.2.1, and AAR, Appendix F: a power and its logarithmic
multiple span the repeated-root Euler solution space. -/
theorem exists_euler_solution_eq_cpow_log_linear_combination {D : Set ℂ}
    {u : ℂ → ℂ} {α : ℂ} (hD : IsOpen D) (hconn : IsPreconnected D)
    (hne : D.Nonempty) (hslit : D ⊆ slitPlane) (hu : AnalyticOnNhd ℂ u D)
    (hode : ∀ z ∈ D, z ^ 2 * deriv (deriv u) z +
      (1 - 2 * α) * z * deriv u z + α ^ 2 * u z = 0) :
    ∃ A B : ℂ, ∀ z ∈ D, u z = A * z ^ α + B * z ^ α * log z := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hf : AnalyticOnNhd ℂ (fun z => z ^ α) D :=
    fun z hz => analyticAt_id.cpow analyticAt_const (hslit hz)
  have hg : AnalyticOnNhd ℂ (fun z => z ^ α * log z) D :=
    fun z hz => (hf z hz).mul (analyticAt_clog (hslit hz))
  have hnorm (v : ℂ → ℂ) (hv : ∀ z ∈ D, z ^ 2 * deriv (deriv v) z +
      (1 - 2 * α) * z * deriv v z + α ^ 2 * v z = 0) :
      ∀ z ∈ D, z ^ 2 * deriv (deriv v) z +
        (1 - α - α) * z * deriv v z + α * α * v z = 0 := by
    intro z hz
    convert hv z hz using 1; ring
  have hW : ODE.wronskian (fun z : ℂ => z ^ α)
      (fun z => z ^ α * log z) z₀ ≠ 0 := by
    rw [ODE.wronskian, mul_comm (z₀ ^ α * log z₀), wronskian_cpow_mul_log α (hslit hz₀)]
    exact cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hslit hz₀)))
  obtain ⟨c, hc, -⟩ := existsUnique_euler_linear_combination_of_wronskian_ne_zero hD hconn hf hg hu
    (fun z hz => slitPlane_ne_zero (hslit hz))
    (fun z hz => euler_equation_cpow α α (hslit hz))
    (hnorm _ (fun z hz => euler_equation_cpow_mul_log α (hslit hz)))
    (hnorm _ hode) hz₀ hW
  exact ⟨c.1, c.2, fun z hz => by simpa only [mul_assoc] using hc z hz⟩

/-- Kristensson, §4.2.3, pp. 47–48: the locally uniform coefficient limits
when two finite Euler singularities coalesce, with scaled exponent sums/products. -/
theorem tendstoLocallyUniformlyOn_coalescing_euler_coefficients
    {α β : ℂ → ℂ} {a k : ℂ}
    (hsum : Tendsto (fun ε => ε * (α ε + β ε)) (𝓝[≠] 0) (𝓝 0))
    (hprod : Tendsto (fun ε => ε ^ 2 * α ε * β ε) (𝓝[≠] 0) (𝓝 (k ^ 2))) :
    TendstoLocallyUniformlyOn
      (fun ε z => (1 - α ε - β ε) / (z - a) +
        (1 + α ε + β ε) / (z - a - ε))
      (fun z => 2 / (z - a)) (𝓝[≠] 0) {a}ᶜ ∧
    TendstoLocallyUniformlyOn
      (fun ε z => α ε * β ε * ε ^ 2 / ((z - a) ^ 2 * (z - a - ε) ^ 2))
      (fun z => k ^ 2 / (z - a) ^ 4) (𝓝[≠] 0) {a}ᶜ := by
  constructor <;> refine isOpen_compl_singleton.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_
  · intro z hz
    have hz' : z - a ≠ 0 := sub_ne_zero.mpr hz
    have he : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_fst
    have hv : Tendsto (fun p : ℂ × ℂ => p.2 - a) (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝 (z - a)) :=
      tendsto_snd.sub_const a
    have hd : Tendsto (fun p : ℂ × ℂ => p.2 - a - p.1)
        (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝 (z - a)) := by simpa using hv.sub he
    have hn : Tendsto (fun p : ℂ × ℂ => p.1 + p.1 * (α p.1 + β p.1))
        (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝 0) := by
      simpa only [add_zero, Function.comp_def] using he.add (hsum.comp tendsto_fst)
    have ht := ((tendsto_const_nhds (x := (2 : ℂ))).div hv hz').add
      (hn.div (hv.mul hd) (mul_ne_zero hz' hz'))
    simp only [zero_div, add_zero] at ht
    have hf : Tendsto (fun p : ℂ × ℂ =>
        (1 - α p.1 - β p.1) / (p.2 - a) +
          (1 + α p.1 + β p.1) / (p.2 - a - p.1))
        (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝 (2 / (z - a))) := by
      apply ht.congr'
      filter_upwards [hv.eventually_ne hz', hd.eventually_ne hz'] with p hp hp'
      dsimp only [Pi.div_apply]
      field_simp [hp, hp']
      ring
    exact (((tendsto_const_nhds (x := (2 : ℂ))).div hv hz').prodMk_nhds hf).mono_right
      (nhds_le_uniformity _)
  · intro z hz
    have hz' : z - a ≠ 0 := sub_ne_zero.mpr hz
    have he : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_fst
    have hv : Tendsto (fun p : ℂ × ℂ => p.2 - a) (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝 (z - a)) :=
      tendsto_snd.sub_const a
    have hd : Tendsto (fun p : ℂ × ℂ => p.2 - a - p.1)
        (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝 (z - a)) := by simpa using hv.sub he
    have hn := hprod.comp (tendsto_fst : Tendsto (fun p : ℂ × ℂ => p.1)
      (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝[≠] 0))
    have ht := hn.div ((hv.pow 2).mul (hd.pow 2))
      (mul_ne_zero (pow_ne_zero 2 hz') (pow_ne_zero 2 hz'))
    have hzpow : (z - a) ^ 2 * (z - a) ^ 2 = (z - a) ^ 4 := by ring
    rw [hzpow] at ht
    have hf : Tendsto (fun p : ℂ × ℂ => α p.1 * β p.1 * p.1 ^ 2 /
        ((p.2 - a) ^ 2 * (p.2 - a - p.1) ^ 2))
        (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝 (k ^ 2 / (z - a) ^ 4)) := by
      apply ht.congr'
      filter_upwards [] with p
      dsimp only [Function.comp_apply, Pi.div_apply]
      ring
    have hfixed : Tendsto (fun p : ℂ × ℂ => k ^ 2 / (p.2 - a) ^ 4)
        (𝓝[≠] 0 ×ˢ 𝓝 z) (𝓝 (k ^ 2 / (z - a) ^ 4)) :=
      (tendsto_const_nhds (x := k ^ 2)).div (hv.pow 4) (pow_ne_zero 4 hz')
    exact (hfixed.prodMk_nhds hf).mono_right (nhds_le_uniformity _)

/-- AAR, Appendix F, p. 642, corrected first-order example: the exponential has
the positive sign in `exp(c/(z-a))` for `(z-a)²u′+cu=0`. -/
theorem hasDerivAt_exp_const_div_sub (a c : ℂ) {z : ℂ} (hz : z ≠ a) :
    HasDerivAt (fun w => exp (c / (w - a)))
      (-(c / (z - a) ^ 2) * exp (c / (z - a))) z := by
  have h := (((hasDerivAt_id z).sub_const a).inv (sub_ne_zero.mpr hz)).const_mul c
  convert h.cexp using 1
  · rfl
  · simp only [div_eq_mul_inv, Pi.inv_apply, id_eq]
    ring

/-- Second derivative of an exponential of an inverse affine coordinate away from its pole. -/
theorem hasDerivAt_deriv_exp_const_div_sub (a c : ℂ) {z : ℂ} (hz : z ≠ a) :
    HasDerivAt (deriv (fun w => exp (c / (w - a))))
      ((2 * c / (z - a) ^ 3 + c ^ 2 / (z - a) ^ 4) * exp (c / (z - a))) z := by
  have heq : deriv (fun w => exp (c / (w - a))) =ᶠ[𝓝 z]
      (fun w => -(c / (w - a) ^ 2) * exp (c / (w - a))) := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (hasDerivAt_exp_const_div_sub a c hw).deriv
  have hc := ((((hasDerivAt_id z).sub_const a).pow 2).inv
    (pow_ne_zero 2 (sub_ne_zero.mpr hz))).const_mul (-c)
  have h := hc.mul (hasDerivAt_exp_const_div_sub a c hz)
  have h' : HasDerivAt (fun w => -(c / (w - a) ^ 2) * exp (c / (w - a)))
      ((2 * c / (z - a) ^ 3 + c ^ 2 / (z - a) ^ 4) * exp (c / (z - a))) z := by
    convert h using 1
    · funext w
      simp only [Pi.inv_apply, Pi.pow_apply, Pi.mul_apply, id_eq, neg_mul,
        div_eq_mul_inv]
    · simp only [Pi.inv_apply, Pi.pow_apply, id_eq]
      field_simp [sub_ne_zero.mpr hz]
      ring
  exact h'.congr_of_eventuallyEq heq

/-- Kristensson, §4.2.3: the exponential inverse-coordinate solutions after
coalescence. Replacing `k` by `-k` gives the second solution. -/
theorem inverse_exponential_equation (a k : ℂ) {z : ℂ} (hz : z ≠ a) :
    (z - a) ^ 4 * deriv (deriv (fun w => exp (I * k / (w - a)))) z +
      2 * (z - a) ^ 3 * deriv (fun w => exp (I * k / (w - a))) z +
        k ^ 2 * exp (I * k / (z - a)) = 0 := by
  rw [(hasDerivAt_deriv_exp_const_div_sub a (I * k) hz).deriv,
    (hasDerivAt_exp_const_div_sub a (I * k) hz).deriv]
  field_simp [sub_ne_zero.mpr hz]
  ring_nf
  simp only [I_sq, mul_neg_one, neg_mul, neg_add_cancel]

/-- Kristensson, §4.2.3: nonzero scaled product gives an irregular singularity
at the coalesced point. -/
theorem linearODEIrregularAt_inverse_fourth_power (a : ℂ) {k : ℂ} (hk : k ≠ 0) :
    LinearODEIrregularAt ![fun z => k ^ 2 / (z - a) ^ 4, fun z => 2 / (z - a)] a := by
  have hnot : ¬LinearODEAtMostRegularAt
      ![fun z => k ^ 2 / (z - a) ^ 4, fun z => 2 / (z - a)] a := by
    intro h
    obtain ⟨g, hg, he⟩ := h 0
    apply pow_ne_zero 2 hk
    apply ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow hg.continuousAt
      (by norm_num : 0 < 2)
    filter_upwards [he, self_mem_nhdsWithin] with z hz hza
    dsimp only [Fin.val_zero, Nat.sub_zero, Matrix.cons_val_zero] at hz
    rw [← hz]
    field_simp [sub_ne_zero.mpr hza]
  exact ⟨fun h => hnot (LinearODEOrdinaryAt.atMostRegular h), hnot⟩

/-- AAR, Appendix F, p. 642: the first-order exponential example has an irregular
singularity when its coefficient is nonzero. -/
theorem linearODEIrregularAt_first_order_inverse_square (a : ℂ) {c : ℂ} (hc : c ≠ 0) :
    LinearODEIrregularAt ![fun z => c / (z - a) ^ 2] a := by
  have hnot : ¬LinearODEAtMostRegularAt ![fun z => c / (z - a) ^ 2] a := by
    intro h
    obtain ⟨g, hg, he⟩ := h 0
    apply hc
    apply ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow hg.continuousAt
      (by norm_num : 0 < 1)
    filter_upwards [he, self_mem_nhdsWithin] with z hz hza
    have hz' : (z - a) * (c / (z - a) ^ 2) = g z := by simpa using hz
    simp only [pow_one]
    calc
      c / (z - a) = (z - a) * (c / (z - a) ^ 2) := by
        field_simp [sub_ne_zero.mpr hza]
      _ = g z := hz'
  exact ⟨fun h => hnot (LinearODEOrdinaryAt.atMostRegular h), hnot⟩


/-- The two inverse exponentials have nonzero Wronskian when `k != 0`.
Kristensson, Chapter 4, §4.2.3, pp. 47–48. -/
theorem wronskian_inverse_exponentials (a k : ℂ) {z : ℂ} (hz : z ≠ a) :
    ODE.wronskian (fun w => exp (I * k / (w - a)))
      (fun w => exp (-(I * k / (w - a)))) z = 2 * I * k / (z - a) ^ 2 := by
  have hneg : deriv (fun w => exp (-(I * k / (w - a)))) z =
      -(-(I * k) / (z - a) ^ 2) * exp (-(I * k / (z - a))) := by
    simpa only [neg_div] using (hasDerivAt_exp_const_div_sub a (-(I * k)) hz).deriv
  rw [ODE.wronskian, hneg, (hasDerivAt_exp_const_div_sub a (I * k) hz).deriv,
    exp_neg]
  field_simp [sub_ne_zero.mpr hz, exp_ne_zero]
  ring

/-- The inverse exponentials span every solution of the coalesced irregular equation
on a connected ordinary domain. Kristensson, Chapter 4, §4.2.3, pp. 47–48. -/
theorem exists_inverse_exponential_linear_combination {U : Set ℂ}
    (hU : IsOpen U) (hconnected : IsPreconnected U) {a k : ℂ} (hk : k ≠ 0)
    (ha : ∀ z ∈ U, z ≠ a) {y : ℂ → ℂ}
    (hy : DifferentiableOn ℂ y U) (hy' : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, (z - a) ^ 4 * deriv (deriv y) z +
      2 * (z - a) ^ 3 * deriv y z + k ^ 2 * y z = 0) :
    ∃ C D : ℂ, ∀ z ∈ U,
      y z = C * exp (I * k / (z - a)) + D * exp (-(I * k / (z - a))) := by
  have hySmooth : ContDiffOn ℂ ∞ y U :=
    (contDiffOn_infty_iff_deriv_of_isOpen hU).mpr
      ⟨hy, (hy'.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn⟩
  by_cases hne : U.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hf (c : ℂ) : AnalyticOnNhd ℂ (fun z => exp (c / (z - a))) U :=
      fun z hz => (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr (ha z hz))).cexp
    have hg : AnalyticOnNhd ℂ (fun z => exp (-(I * k / (z - a)))) U := by
      simpa only [neg_div] using hf (-(I * k))
    have hnorm {v : ℂ → ℂ} (hv : ∀ z ∈ U, (z - a) ^ 4 * deriv (deriv v) z +
        2 * (z - a) ^ 3 * deriv v z + k ^ 2 * v z = 0)
        {z : ℂ} (hz : z ∈ U) :
        deriv (deriv v) z = (-2 / (z - a)) * deriv v z +
          (-(k ^ 2) / (z - a) ^ 4) * v z := by
      field_simp [sub_ne_zero.mpr (ha z hz)]
      linear_combination hv z hz
    have hgeq : ∀ z ∈ U, (z - a) ^ 4 *
        deriv (deriv (fun w => exp (-(I * k / (w - a))))) z +
        2 * (z - a) ^ 3 * deriv (fun w => exp (-(I * k / (w - a)))) z +
        k ^ 2 * exp (-(I * k / (z - a))) = 0 := by
      intro z hz
      simpa only [mul_neg, neg_div, neg_sq] using
        inverse_exponential_equation a (-k) (ha z hz)
    have hW : ODE.wronskian (fun w => exp (I * k / (w - a)))
        (fun w => exp (-(I * k / (w - a)))) z₀ ≠ 0 := by
      rw [wronskian_inverse_exponentials a k (ha z₀ hz₀)]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hk)
        (pow_ne_zero _ (sub_ne_zero.mpr (ha z₀ hz₀)))
    obtain ⟨c, hc, -⟩ := ODE.existsUnique_linearCombination_of_analytic_of_wronskian_ne_zero
      hU hconnected (hf (I * k)) hg
      ((hySmooth.differentiableOn (by simp)).analyticOnNhd hU) hz₀ (p := fun z => -2 / (z - a))
      (q := fun z => -(k ^ 2) / (z - a) ^ 4) (by fun_prop (disch :=
        exact sub_ne_zero.mpr (ha z₀ hz₀)))
      (by fun_prop (disch := exact pow_ne_zero 4 (sub_ne_zero.mpr (ha z₀ hz₀))))
      (fun z hz => hnorm (fun w hw => inverse_exponential_equation a k (ha w hw)) hz)
      (fun z hz => hnorm hgeq hz) (fun z hz => hnorm hode hz) hW
    exact ⟨c.1, c.2, hc⟩
  · exact ⟨0, 0, fun z hz => False.elim (hne ⟨z, hz⟩)⟩

/-- The two-finite-singularity Euler pullback is ordinary at infinity.
Kristensson, Chapter 4, (4.1), pp. 46–47. -/
theorem linearODEOrdinaryAtInfinity_mobius_euler (a b α β : ℂ) :
    LinearODEOrdinaryAtInfinity
      ![fun z => α * β * (a - b) ^ 2 / ((z - a) ^ 2 * (z - b) ^ 2),
        fun z => (1 - α - β) / (z - a) + (1 + α + β) / (z - b)] := by
  let q := fun z => α * β * (a - b) ^ 2 / ((z - a) ^ 2 * (z - b) ^ 2)
  let p := fun z => (1 - α - β) / (z - a) + (1 + α + β) / (z - b)
  have he : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 ∧ 1 - a * u ≠ 0 ∧ 1 - b * u ≠ 0 := by
    have ha : ContinuousAt (fun u : ℂ => 1 - a * u) 0 := by fun_prop
    have hb : ContinuousAt (fun u : ℂ => 1 - b * u) 0 := by fun_prop
    have ha' : ∀ᶠ u : ℂ in 𝓝 0, 1 - a * u ≠ 0 :=
      ha.tendsto.eventually_ne (by simp)
    have hb' : ∀ᶠ u : ℂ in 𝓝 0, 1 - b * u ≠ 0 :=
      hb.tendsto.eventually_ne (by simp)
    filter_upwards [self_mem_nhdsWithin,
      ha'.filter_mono nhdsWithin_le_nhds,
      hb'.filter_mono nhdsWithin_le_nhds] with u hu hau hbu
    exact ⟨hu, hau, hbu⟩
  intro j
  have hj : j = 0 ∨ j = 1 := by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hj with rfl | rfl
  · refine ⟨fun u => α * β * (a - b) ^ 2 / ((1 - a * u) ^ 2 * (1 - b * u) ^ 2),
      ?_, ?_⟩
    · have hden : AnalyticAt ℂ
          (fun u : ℂ => (1 - a * u) ^ 2 * (1 - b * u) ^ 2) 0 := by fun_prop
      have hnum : AnalyticAt ℂ (fun _ : ℂ => α * β * (a - b) ^ 2) 0 := analyticAt_const
      exact hnum.div hden (by simp)
    · filter_upwards [he] with u hu
      refine Eq.trans (b := q u⁻¹ / u ^ 4) ?_ ?_
      · simpa only [p, q] using (linearODEReciprocalCoeff_two p q hu.1).1
      dsimp only [q]
      have haform : u⁻¹ - a = (1 - a * u) / u := by field_simp [hu.1]
      have hbform : u⁻¹ - b = (1 - b * u) / u := by field_simp [hu.1]
      rw [haform, hbform]
      field_simp [hu.1, hu.2.1, hu.2.2]
  · refine ⟨fun u => ((α + β) * (a - b) - a - b + 2 * a * b * u) /
      ((1 - a * u) * (1 - b * u)), ?_, ?_⟩
    · have hnum : AnalyticAt ℂ
          (fun u : ℂ => (α + β) * (a - b) - a - b + 2 * a * b * u) 0 := by fun_prop
      have hden : AnalyticAt ℂ (fun u : ℂ => (1 - a * u) * (1 - b * u)) 0 := by fun_prop
      exact hnum.div hden (by simp)
    · filter_upwards [he] with u hu
      refine Eq.trans (b := 2 / u - p u⁻¹ / u ^ 2) ?_ ?_
      · simpa only [p, q] using (linearODEReciprocalCoeff_two p q hu.1).2
      dsimp only [p]
      have haform : u⁻¹ - a = (1 - a * u) / u := by field_simp [hu.1]
      have hbform : u⁻¹ - b = (1 - b * u) / u := by field_simp [hu.1]
      rw [haform, hbform]
      have hda : 1 - u * a ≠ 0 := by simpa only [mul_comm] using hu.2.1
      have hdb : 1 - u * b ≠ 0 := by simpa only [mul_comm] using hu.2.2
      have hdab : 1 - u * a - u * b + u ^ 2 * a * b ≠ 0 := by
        convert mul_ne_zero hda hdb using 1
        ring
      field_simp [hu.1, hu.2.1, hu.2.2, hda, hdb, hdab]
      ring

/-- A supplied analytic logarithm of a Möbius coordinate has its logarithmic derivative. -/
theorem hasDerivAt_logarithm_mobius {U : Set ℂ} (hU : IsOpen U)
    {a b : ℂ} (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b))
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt L ((a - b) / ((z - a) * (z - b))) z := by
  have h := (hL z hz).differentiableAt.hasDerivAt.cexp
  have heq : (fun w : ℂ => (w - a) / (w - b)) =ᶠ[𝓝 z] (fun w => exp (L w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw using (hexp w hw).symm
  have hm := ((hasDerivAt_id z).sub_const a).div
    ((hasDerivAt_id z).sub_const b) (sub_ne_zero.mpr (hb z hz))
  have hd := (h.congr_of_eventuallyEq heq).unique hm
  rw [hexp z hz] at hd
  have hd' : deriv L z = (a - b) / ((z - a) * (z - b)) := by
    apply (mul_left_cancel₀ (div_ne_zero (sub_ne_zero.mpr (ha z hz))
      (sub_ne_zero.mpr (hb z hz))))
    calc
      (z - a) / (z - b) * deriv L z = (a - b) / (z - b) ^ 2 := by
        convert hd using 1; dsimp only [id_eq]; ring
      _ = (z - a) / (z - b) * ((a - b) / ((z - a) * (z - b))) := by
        field_simp [sub_ne_zero.mpr (ha z hz), sub_ne_zero.mpr (hb z hz)]
  rw [← hd']
  exact (hL z hz).differentiableAt.hasDerivAt

/-- The first derivative of a power of a Möbius coordinate on a chosen logarithm branch. -/
theorem hasDerivAt_exp_mul_mobius_logarithm {U : Set ℂ} (hU : IsOpen U)
    {a b : ℂ} (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b))
    (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => exp (α * L w))
      (α * exp (α * L z) * (a - b) / ((z - a) * (z - b))) z := by
  convert ((hasDerivAt_logarithm_mobius hU ha hb hL hexp hz).const_mul α).cexp using 1
  ring

/-- The second derivative of a power of a Möbius coordinate on a chosen logarithm branch. -/
theorem hasDerivAt_deriv_exp_mul_mobius_logarithm {U : Set ℂ} (hU : IsOpen U)
    {a b : ℂ} (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b))
    (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (deriv (fun w => exp (α * L w)))
      (exp (α * L z) * (α ^ 2 * (a - b) ^ 2 - α * (a - b) * (2 * z - a - b)) /
        ((z - a) ^ 2 * (z - b) ^ 2)) z := by
  have heq : deriv (fun w => exp (α * L w)) =ᶠ[𝓝 z]
      (fun w => α * exp (α * L w) * (a - b) / ((w - a) * (w - b))) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (hasDerivAt_exp_mul_mobius_logarithm hU ha hb hL hexp α hw).deriv
  have hfirst := hasDerivAt_exp_mul_mobius_logarithm hU ha hb hL hexp α hz
  have h := ((hfirst.const_mul α).mul_const (a - b)).div
      (((hasDerivAt_id z).sub_const a).mul ((hasDerivAt_id z).sub_const b))
      (mul_ne_zero (sub_ne_zero.mpr (ha z hz)) (sub_ne_zero.mpr (hb z hz)))
  have h' : HasDerivAt
      (fun w => α * exp (α * L w) * (a - b) / ((w - a) * (w - b)))
      (exp (α * L z) * (α ^ 2 * (a - b) ^ 2 - α * (a - b) * (2 * z - a - b)) /
        ((z - a) ^ 2 * (z - b) ^ 2)) z := by
    convert h using 1
    · rfl
    · simp only [id_eq, Pi.mul_apply]
      field_simp [sub_ne_zero.mpr (ha z hz), sub_ne_zero.mpr (hb z hz)]
      ring
  exact h'.congr_of_eventuallyEq heq

/-- The derivative of a logarithmic companion on a chosen Möbius-coordinate branch. -/
theorem hasDerivAt_exp_mul_mobius_logarithm_mul_logarithm {U : Set ℂ}
    (hU : IsOpen U) {a b : ℂ} (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b))
    (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => exp (α * L w) * L w)
      ((α * L z + 1) * exp (α * L z) * (a - b) / ((z - a) * (z - b))) z := by
  convert (hasDerivAt_exp_mul_mobius_logarithm hU ha hb hL hexp α hz).mul
    (hasDerivAt_logarithm_mobius hU ha hb hL hexp hz) using 1
  ring

/-- The second derivative of a logarithmic companion on a Möbius-coordinate branch. -/
theorem hasDerivAt_deriv_exp_mul_mobius_logarithm_mul_logarithm {U : Set ℂ}
    (hU : IsOpen U) {a b : ℂ} (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b))
    (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (deriv (fun w => exp (α * L w) * L w))
      (exp (α * L z) *
        ((α ^ 2 * (a - b) ^ 2 - α * (a - b) * (2 * z - a - b)) * L z +
          (2 * α * (a - b) ^ 2 - (a - b) * (2 * z - a - b))) /
        ((z - a) ^ 2 * (z - b) ^ 2)) z := by
  have heq : deriv (fun w => exp (α * L w) * L w) =ᶠ[𝓝 z]
      (fun w => (α * L w + 1) * exp (α * L w) * (a - b) /
        ((w - a) * (w - b))) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (hasDerivAt_exp_mul_mobius_logarithm_mul_logarithm
      hU ha hb hL hexp α hw).deriv
  have h := (((((hasDerivAt_logarithm_mobius hU ha hb hL hexp hz).const_mul α).add_const 1).mul
      (hasDerivAt_exp_mul_mobius_logarithm hU ha hb hL hexp α hz)).mul_const (a - b)).div
      (((hasDerivAt_id z).sub_const a).mul ((hasDerivAt_id z).sub_const b))
      (mul_ne_zero (sub_ne_zero.mpr (ha z hz)) (sub_ne_zero.mpr (hb z hz)))
  have h' : HasDerivAt
      (fun w => (α * L w + 1) * exp (α * L w) * (a - b) /
        ((w - a) * (w - b)))
      (exp (α * L z) *
        ((α ^ 2 * (a - b) ^ 2 - α * (a - b) * (2 * z - a - b)) * L z +
          (2 * α * (a - b) ^ 2 - (a - b) * (2 * z - a - b))) /
        ((z - a) ^ 2 * (z - b) ^ 2)) z := by
    convert h using 1
    · rfl
    · simp only [id_eq, Pi.mul_apply]
      field_simp [sub_ne_zero.mpr (ha z hz), sub_ne_zero.mpr (hb z hz)]
      ring
  exact h'.congr_of_eventuallyEq heq

/-- The logarithmic companion solves the repeated-root Möbius-Euler equation. -/
theorem mobius_euler_equation_exp_log_mul_log {U : Set ℂ} (hU : IsOpen U)
    {a b α : ℂ} (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b)) :
    ∀ z ∈ U, deriv (deriv (fun w => exp (α * L w) * L w)) z +
      ((1 - 2 * α) / (z - a) + (1 + 2 * α) / (z - b)) *
        deriv (fun w => exp (α * L w) * L w) z +
      α ^ 2 * (a - b) ^ 2 / ((z - a) ^ 2 * (z - b) ^ 2) *
        (exp (α * L z) * L z) = 0 := by
  intro z hz
  rw [(hasDerivAt_deriv_exp_mul_mobius_logarithm_mul_logarithm
      hU ha hb hL hexp α hz).deriv,
    (hasDerivAt_exp_mul_mobius_logarithm_mul_logarithm hU ha hb hL hexp α hz).deriv]
  field_simp [sub_ne_zero.mpr (ha z hz), sub_ne_zero.mpr (hb z hz)]
  ring

/-- The Wronskian of distinct powers on a chosen Möbius-coordinate logarithm branch. -/
theorem wronskian_exp_mobius_log {U : Set ℂ} (hU : IsOpen U)
    {a b : ℂ} (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b))
    (α β : ℂ) {z : ℂ} (hz : z ∈ U) :
    ODE.wronskian (fun w => exp (α * L w)) (fun w => exp (β * L w)) z =
      (β - α) * (a - b) * exp ((α + β) * L z) / ((z - a) * (z - b)) := by
  rw [ODE.wronskian,
    (hasDerivAt_exp_mul_mobius_logarithm hU ha hb hL hexp β hz).deriv,
    (hasDerivAt_exp_mul_mobius_logarithm hU ha hb hL hexp α hz).deriv,
    add_mul, exp_add]
  ring

/-- The Wronskian of a power and its Möbius-coordinate logarithmic companion. -/
theorem wronskian_exp_mobius_log_mul_log {U : Set ℂ} (hU : IsOpen U)
    {a b : ℂ} (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b))
    (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    ODE.wronskian (fun w => exp (α * L w)) (fun w => exp (α * L w) * L w) z =
      (a - b) * exp ((2 * α) * L z) / ((z - a) * (z - b)) := by
  rw [ODE.wronskian,
    (hasDerivAt_exp_mul_mobius_logarithm_mul_logarithm hU ha hb hL hexp α hz).deriv,
    (hasDerivAt_exp_mul_mobius_logarithm hU ha hb hL hexp α hz).deriv,
    show (2 * α) * L z = α * L z + α * L z by ring, exp_add]
  ring

/-- A chosen logarithm of the Mobius coordinate gives a genuine analytic power
solution of the two-finite-singularity equation. Kristensson, Chapter 4,
(4.1), pp. 46–47. -/
theorem mobius_euler_equation_exp_log {U : Set ℂ} (hU : IsOpen U)
    {a b α β : ℂ} (hab : a ≠ b) (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b)) :
    ∀ z ∈ U, deriv (deriv (fun w => exp (α * L w))) z +
      ((1 - α - β) / (z - a) + (1 + α + β) / (z - b)) *
        deriv (fun w => exp (α * L w)) z +
      α * β * (a - b) ^ 2 / ((z - a) ^ 2 * (z - b) ^ 2) * exp (α * L z) = 0 := by
  intro z hz
  apply (mul_left_cancel₀ (sub_ne_zero.mpr hab))
  rw [mul_zero]
  rw [(hasDerivAt_deriv_exp_mul_mobius_logarithm hU ha hb hL hexp α hz).deriv,
    (hasDerivAt_exp_mul_mobius_logarithm hU ha hb hL hexp α hz).deriv]
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr (ha z hz),
    sub_ne_zero.mpr (hb z hz)]
  ring

/-- Distinct-exponent powers of the Mobius coordinate form a basis on a chosen
logarithm branch. Kristensson, Chapter 4, (4.1), pp. 46–47. -/
theorem exists_mobius_euler_linear_combination {U : Set ℂ}
    (hU : IsOpen U) (hconnected : IsPreconnected U)
    {a b α β : ℂ} (hab : a ≠ b) (hαβ : α ≠ β)
    (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L y : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b))
    (hy : DifferentiableOn ℂ y U) (hy' : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, deriv (deriv y) z +
      ((1 - α - β) / (z - a) + (1 + α + β) / (z - b)) * deriv y z +
      α * β * (a - b) ^ 2 / ((z - a) ^ 2 * (z - b) ^ 2) * y z = 0) :
    ∃ C D : ℂ, ∀ z ∈ U, y z = C * exp (α * L z) + D * exp (β * L z) := by
  have hySmooth : ContDiffOn ℂ ∞ y U :=
    (contDiffOn_infty_iff_deriv_of_isOpen hU).mpr
      ⟨hy, (hy'.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn⟩
  by_cases hne : U.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hf (c : ℂ) : AnalyticOnNhd ℂ (fun z => exp (c * L z)) U :=
      fun z hz => (analyticAt_const.mul (hL z hz)).cexp
    let P := fun z => (1 - α - β) / (z - a) + (1 + α + β) / (z - b)
    let Q := fun z => α * β * (a - b) ^ 2 / ((z - a) ^ 2 * (z - b) ^ 2)
    have hnorm {v : ℂ → ℂ} (hv : ∀ z ∈ U, deriv (deriv v) z +
        P z * deriv v z + Q z * v z = 0) {z : ℂ} (hz : z ∈ U) :
        deriv (deriv v) z = (-P z) * deriv v z + (-Q z) * v z := by
      linear_combination hv z hz
    have hfeq := mobius_euler_equation_exp_log hU hab ha hb hL hexp (α := α) (β := β)
    have hgeq : ∀ z ∈ U, deriv (deriv (fun w => exp (β * L w))) z +
        P z * deriv (fun w => exp (β * L w)) z + Q z * exp (β * L z) = 0 := by
      intro z hz
      convert mobius_euler_equation_exp_log hU hab ha hb hL hexp
        (α := β) (β := α) z hz using 1; dsimp only [P, Q]; ring
    have hW : ODE.wronskian (fun w => exp (α * L w))
        (fun w => exp (β * L w)) z₀ ≠ 0 := by
      rw [wronskian_exp_mobius_log hU ha hb hL hexp α β hz₀]
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hαβ.symm) (sub_ne_zero.mpr hab))
          (exp_ne_zero _))
        (mul_ne_zero (sub_ne_zero.mpr (ha z₀ hz₀)) (sub_ne_zero.mpr (hb z₀ hz₀)))
    obtain ⟨c, hc, -⟩ := ODE.existsUnique_linearCombination_of_analytic_of_wronskian_ne_zero
      hU hconnected (hf α) (hf β) ((hySmooth.differentiableOn (by simp)).analyticOnNhd hU)
      hz₀ (p := fun z => -P z) (q := fun z => -Q z)
      (by dsimp only [P]; fun_prop (disch :=
        first
        | exact sub_ne_zero.mpr (ha z₀ hz₀)
        | exact sub_ne_zero.mpr (hb z₀ hz₀)
        | exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (ha z₀ hz₀)))
            (pow_ne_zero 2 (sub_ne_zero.mpr (hb z₀ hz₀)))))
      (by dsimp only [Q]; fun_prop (disch :=
        first
        | exact sub_ne_zero.mpr (ha z₀ hz₀)
        | exact sub_ne_zero.mpr (hb z₀ hz₀)
        | exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (ha z₀ hz₀)))
            (pow_ne_zero 2 (sub_ne_zero.mpr (hb z₀ hz₀)))))
      (fun z hz => hnorm hfeq hz) (fun z hz => hnorm hgeq hz)
      (fun z hz => hnorm hode hz) hW
    exact ⟨c.1, c.2, hc⟩
  · exact ⟨0, 0, fun z hz => False.elim (hne ⟨z, hz⟩)⟩

/-- Equal exponents require the logarithmic second Mobius-Euler solution.
Kristensson, Chapter 4, (4.1), pp. 46–47. -/
theorem exists_mobius_euler_log_linear_combination {U : Set ℂ}
    (hU : IsOpen U) (hconnected : IsPreconnected U) {a b α : ℂ} (hab : a ≠ b)
    (ha : ∀ z ∈ U, z ≠ a) (hb : ∀ z ∈ U, z ≠ b)
    {L y : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = (z - a) / (z - b))
    (hy : DifferentiableOn ℂ y U) (hy' : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, deriv (deriv y) z +
      ((1 - 2 * α) / (z - a) + (1 + 2 * α) / (z - b)) * deriv y z +
      α ^ 2 * (a - b) ^ 2 / ((z - a) ^ 2 * (z - b) ^ 2) * y z = 0) :
    ∃ C D : ℂ, ∀ z ∈ U, y z = exp (α * L z) * (C + D * L z) := by
  have hySmooth : ContDiffOn ℂ ∞ y U :=
    (contDiffOn_infty_iff_deriv_of_isOpen hU).mpr
      ⟨hy, (hy'.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn⟩
  by_cases hne : U.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hf : AnalyticOnNhd ℂ (fun z => exp (α * L z)) U :=
      fun z hz => (analyticAt_const.mul (hL z hz)).cexp
    have hg : AnalyticOnNhd ℂ (fun z => exp (α * L z) * L z) U :=
      fun z hz => (hf z hz).mul (hL z hz)
    let P := fun z => (1 - 2 * α) / (z - a) + (1 + 2 * α) / (z - b)
    let Q := fun z => α ^ 2 * (a - b) ^ 2 / ((z - a) ^ 2 * (z - b) ^ 2)
    have hnorm {v : ℂ → ℂ} (hv : ∀ z ∈ U, deriv (deriv v) z +
        P z * deriv v z + Q z * v z = 0) {z : ℂ} (hz : z ∈ U) :
        deriv (deriv v) z = (-P z) * deriv v z + (-Q z) * v z := by
      linear_combination hv z hz
    have hfeq : ∀ z ∈ U, deriv (deriv (fun w => exp (α * L w))) z +
        P z * deriv (fun w => exp (α * L w)) z + Q z * exp (α * L z) = 0 := by
      intro z hz
      convert mobius_euler_equation_exp_log hU hab ha hb hL hexp
        (α := α) (β := α) z hz using 1; dsimp only [P, Q]; ring
    have hgeq := mobius_euler_equation_exp_log_mul_log hU ha hb hL hexp (α := α)
    have hW : ODE.wronskian (fun w => exp (α * L w))
        (fun w => exp (α * L w) * L w) z₀ ≠ 0 := by
      rw [wronskian_exp_mobius_log_mul_log hU ha hb hL hexp α hz₀]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (exp_ne_zero _))
        (mul_ne_zero (sub_ne_zero.mpr (ha z₀ hz₀)) (sub_ne_zero.mpr (hb z₀ hz₀)))
    obtain ⟨c, hc, -⟩ := ODE.existsUnique_linearCombination_of_analytic_of_wronskian_ne_zero
      hU hconnected hf hg ((hySmooth.differentiableOn (by simp)).analyticOnNhd hU)
      hz₀ (p := fun z => -P z) (q := fun z => -Q z)
      (by dsimp only [P]; fun_prop (disch :=
        first
        | exact sub_ne_zero.mpr (ha z₀ hz₀)
        | exact sub_ne_zero.mpr (hb z₀ hz₀)
        | exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (ha z₀ hz₀)))
            (pow_ne_zero 2 (sub_ne_zero.mpr (hb z₀ hz₀)))))
      (by dsimp only [Q]; fun_prop (disch :=
        first
        | exact sub_ne_zero.mpr (ha z₀ hz₀)
        | exact sub_ne_zero.mpr (hb z₀ hz₀)
        | exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (ha z₀ hz₀)))
            (pow_ne_zero 2 (sub_ne_zero.mpr (hb z₀ hz₀)))))
      (fun z hz => hnorm hfeq hz) (fun z hz => hnorm hgeq hz)
      (fun z hz => hnorm hode hz) hW
    refine ⟨c.1, c.2, fun z hz => ?_⟩
    rw [hc z hz]
    ring
  · exact ⟨0, 0, fun z hz => False.elim (hne ⟨z, hz⟩)⟩

/-- A supplied analytic logarithm has derivative equal to the inverse coordinate. -/
theorem hasDerivAt_logarithm_of_exp_eq {U : Set ℂ} (hU : IsOpen U) {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L U) (hexp : ∀ z ∈ U, exp (L z) = z)
    {z : ℂ} (hz : z ∈ U) : HasDerivAt L z⁻¹ z := by
  have h := (hL z hz).differentiableAt.hasDerivAt.cexp
  have heq : id =ᶠ[𝓝 z] (fun w => exp (L w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw using (hexp w hw).symm
  have hd := (h.congr_of_eventuallyEq heq).unique (hasDerivAt_id z)
  have hzero : z ≠ 0 := (hexp z hz) ▸ exp_ne_zero (L z)
  have hderiv : deriv L z = z⁻¹ := by
    rw [hexp z hz] at hd
    apply (mul_left_cancel₀ hzero)
    simpa only [mul_inv_cancel₀ hzero] using hd
  rw [← hderiv]
  exact (hL z hz).differentiableAt.hasDerivAt

/-- Differentiation of a power formed using a supplied analytic logarithm. -/
theorem hasDerivAt_exp_mul_logarithm {U : Set ℂ} (hU : IsOpen U) {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L U) (hexp : ∀ z ∈ U, exp (L z) = z)
    (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => exp (α * L w)) (α * exp (α * L z) / z) z := by
  convert ((hasDerivAt_logarithm_of_exp_eq hU hL hexp hz).const_mul α).cexp using 1
  simp only [div_eq_mul_inv]
  ring

/-- Second derivative of a power formed using a supplied analytic logarithm. -/
theorem hasDerivAt_deriv_exp_mul_logarithm {U : Set ℂ} (hU : IsOpen U)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = z) (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (deriv (fun w => exp (α * L w)))
      (α * (α - 1) * exp (α * L z) / z ^ 2) z := by
  have hzero : z ≠ 0 := (hexp z hz) ▸ exp_ne_zero (L z)
  have heq : deriv (fun w => exp (α * L w)) =ᶠ[𝓝 z]
      (fun w => α * exp (α * L w) / w) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (hasDerivAt_exp_mul_logarithm hU hL hexp α hw).deriv
  have h := ((hasDerivAt_exp_mul_logarithm hU hL hexp α hz).const_mul α).div
    (hasDerivAt_id z) hzero
  have h' : HasDerivAt (fun w => α * exp (α * L w) / w)
      (α * (α - 1) * exp (α * L z) / z ^ 2) z := by
    convert h using 1
    · rfl
    · simp only [id_eq]
      field_simp [hzero]
  exact h'.congr_of_eventuallyEq heq

/-- Differentiation of a logarithmic multiple of a power on a supplied logarithm branch. -/
theorem hasDerivAt_exp_mul_logarithm_mul_logarithm {U : Set ℂ} (hU : IsOpen U)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = z) (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => exp (α * L w) * L w)
      ((α * L z + 1) * exp (α * L z) / z) z := by
  convert (hasDerivAt_exp_mul_logarithm hU hL hexp α hz).mul
    (hasDerivAt_logarithm_of_exp_eq hU hL hexp hz) using 1
  simp only [div_eq_mul_inv]
  ring

/-- Second derivative of a logarithmic multiple on a supplied logarithm branch. -/
theorem hasDerivAt_deriv_exp_mul_logarithm_mul_logarithm {U : Set ℂ}
    (hU : IsOpen U) {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U)
    (hexp : ∀ z ∈ U, exp (L z) = z) (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (deriv (fun w => exp (α * L w) * L w))
      ((α * (α - 1) * L z + 2 * α - 1) * exp (α * L z) / z ^ 2) z := by
  have hzero : z ≠ 0 := (hexp z hz) ▸ exp_ne_zero (L z)
  have heq : deriv (fun w => exp (α * L w) * L w) =ᶠ[𝓝 z]
      (fun w => (α * L w + 1) * exp (α * L w) / w) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (hasDerivAt_exp_mul_logarithm_mul_logarithm hU hL hexp α hw).deriv
  have h := ((((hasDerivAt_logarithm_of_exp_eq hU hL hexp hz).const_mul α).add_const 1).mul
    (hasDerivAt_exp_mul_logarithm hU hL hexp α hz)).div (hasDerivAt_id z) hzero
  have h' : HasDerivAt (fun w => (α * L w + 1) * exp (α * L w) / w)
      ((α * (α - 1) * L z + 2 * α - 1) * exp (α * L z) / z ^ 2) z := by
    convert h using 1
    · rfl
    · simp only [id_eq, Pi.mul_apply]
      field_simp [hzero]
      ring
  exact h'.congr_of_eventuallyEq heq

/-- The Euler power solution on any supplied analytic logarithm branch.
The equation is independent of the additive integral multiple in the logarithm.
Kristensson, Chapter 4, §4.2.1, p. 45; AAR, Appendix F. -/
theorem euler_equation_exp_log {U : Set ℂ} (hU : IsOpen U) {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L U) (hexp : ∀ z ∈ U, exp (L z) = z)
    (α β : ℂ) {z : ℂ} (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (fun w => exp (α * L w))) z +
      (1 - α - β) * z * deriv (fun w => exp (α * L w)) z +
        α * β * exp (α * L z) = 0 := by
  have hzero : z ≠ 0 := (hexp z hz) ▸ exp_ne_zero (L z)
  rw [(hasDerivAt_deriv_exp_mul_logarithm hU hL hexp α hz).deriv,
    (hasDerivAt_exp_mul_logarithm hU hL hexp α hz).deriv]
  field_simp [hzero]
  ring

/-- The repeated-root logarithmic solution on an arbitrary analytic log branch.
Kristensson, Chapter 4, §4.2.1, p. 45; AAR, Appendix F. -/
theorem euler_equation_exp_log_mul_log {U : Set ℂ} (hU : IsOpen U) {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L U) (hexp : ∀ z ∈ U, exp (L z) = z)
    (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (fun w => exp (α * L w) * L w)) z +
      (1 - 2 * α) * z * deriv (fun w => exp (α * L w) * L w) z +
        α ^ 2 * (exp (α * L z) * L z) = 0 := by
  have hzero : z ≠ 0 := (hexp z hz) ▸ exp_ne_zero (L z)
  rw [(hasDerivAt_deriv_exp_mul_logarithm_mul_logarithm hU hL hexp α hz).deriv,
    (hasDerivAt_exp_mul_logarithm_mul_logarithm hU hL hexp α hz).deriv]
  field_simp [hzero]
  ring

/-- The Wronskian of the distinct-root Euler functions on any logarithm branch.
Kristensson, Chapter 4, §4.2.1, p. 45. -/
theorem wronskian_exp_log {U : Set ℂ} (hU : IsOpen U) {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L U) (hexp : ∀ z ∈ U, exp (L z) = z)
    (α β : ℂ) {z : ℂ} (hz : z ∈ U) :
    exp (α * L z) * deriv (fun w => exp (β * L w)) z -
      deriv (fun w => exp (α * L w)) z * exp (β * L z) =
        (β - α) * exp ((α + β - 1) * L z) := by
  rw [(hasDerivAt_exp_mul_logarithm hU hL hexp β hz).deriv,
    (hasDerivAt_exp_mul_logarithm hU hL hexp α hz).deriv]
  rw [show (α + β - 1) * L z = (α * L z + β * L z) - L z by ring,
    exp_sub, exp_add, hexp z hz]
  ring

/-- The Wronskian of the repeated-root Euler functions on any logarithm branch.
Kristensson, Chapter 4, §4.2.1, p. 45. -/
theorem wronskian_exp_log_mul_log {U : Set ℂ} (hU : IsOpen U) {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L U) (hexp : ∀ z ∈ U, exp (L z) = z)
    (α : ℂ) {z : ℂ} (hz : z ∈ U) :
    exp (α * L z) * deriv (fun w => exp (α * L w) * L w) z -
      deriv (fun w => exp (α * L w)) z * (exp (α * L z) * L z) =
        exp ((2 * α - 1) * L z) := by
  rw [(hasDerivAt_exp_mul_logarithm_mul_logarithm hU hL hexp α hz).deriv,
    (hasDerivAt_exp_mul_logarithm hU hL hexp α hz).deriv]
  rw [sub_mul, exp_sub, one_mul, hexp z hz]
  rw [show 2 * α * L z = α * L z + α * L z by ring, exp_add]
  ring

/-- The distinct-root Euler basis spans every analytic solution on a connected
open logarithm domain, with unique constant coefficients. Kristensson,
Chapter 4, §4.2.1, p. 45; AAR, Appendix F. -/
theorem existsUnique_euler_solution_exp_log_linear_combination {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hne : U.Nonempty)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U) (hexp : ∀ z ∈ U, exp (L z) = z)
    {α β : ℂ} (hαβ : α ≠ β) {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv u) z +
      (1 - α - β) * z * deriv u z + α * β * u z = 0) :
    ∃! C : ℂ × ℂ, ∀ z ∈ U, u z = C.1 * exp (α * L z) + C.2 * exp (β * L z) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hf (c : ℂ) : AnalyticOnNhd ℂ (fun z => exp (c * L z)) U :=
    fun z hz => (analyticAt_const.mul (hL z hz)).cexp
  refine existsUnique_euler_linear_combination_of_wronskian_ne_zero hU hconn (hf α) (hf β) hu
    (fun z hz => hexp z hz ▸ exp_ne_zero (L z))
    (fun z hz => euler_equation_exp_log hU hL hexp α β hz) ?_ hode hz₀ ?_
  · intro z hz
    have h := euler_equation_exp_log hU hL hexp β α hz
    convert h using 1; ring
  · rw [ODE.wronskian]
    rw [mul_comm (exp (β * L z₀))]
    rw [wronskian_exp_log hU hL hexp α β hz₀]
    exact mul_ne_zero (sub_ne_zero.mpr hαβ.symm) (exp_ne_zero _)

/-- The repeated-root Euler basis spans every analytic solution on a connected
open logarithm domain, with unique constant coefficients. Kristensson,
Chapter 4, §4.2.1, p. 45; AAR, Appendix F. -/
theorem existsUnique_euler_solution_exp_log_mul_log_linear_combination {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hne : U.Nonempty)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U) (hexp : ∀ z ∈ U, exp (L z) = z)
    {α : ℂ} {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv u) z +
      (1 - 2 * α) * z * deriv u z + α ^ 2 * u z = 0) :
    ∃! C : ℂ × ℂ, ∀ z ∈ U,
      u z = C.1 * exp (α * L z) + C.2 * exp (α * L z) * L z := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hf : AnalyticOnNhd ℂ (fun z => exp (α * L z)) U :=
    fun z hz => (analyticAt_const.mul (hL z hz)).cexp
  have hg : AnalyticOnNhd ℂ (fun z => exp (α * L z) * L z) U :=
    fun z hz => (hf z hz).mul (hL z hz)
  have hnorm (v : ℂ → ℂ) (hv : ∀ z ∈ U, z ^ 2 * deriv (deriv v) z +
      (1 - 2 * α) * z * deriv v z + α ^ 2 * v z = 0) :
      ∀ z ∈ U, z ^ 2 * deriv (deriv v) z +
        (1 - α - α) * z * deriv v z + α * α * v z = 0 := by
    intro z hz
    convert hv z hz using 1; ring
  have hW : ODE.wronskian (fun z => exp (α * L z))
      (fun z => exp (α * L z) * L z) z₀ ≠ 0 := by
    rw [ODE.wronskian, mul_comm (exp (α * L z₀) * L z₀),
      wronskian_exp_log_mul_log hU hL hexp α hz₀]
    exact exp_ne_zero _
  have h := existsUnique_euler_linear_combination_of_wronskian_ne_zero hU hconn hf hg hu
    (fun z hz => hexp z hz ▸ exp_ne_zero (L z))
    (fun z hz => euler_equation_exp_log hU hL hexp α α hz)
    (hnorm _ (fun z hz => euler_equation_exp_log_mul_log hU hL hexp α hz))
    (hnorm _ hode) hz₀ hW
  simpa only [mul_assoc] using h

end Complex
