/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreen
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact vanishing of adjacent complex Liouville–Green endpoint errors

Olver, *Asymptotics and Special Functions*, Chapter 13, Theorem 13.1,
pp. 508–510. Analytic complex-power asymptotics yield
error-density decay on interior sectors. The joining progressive paths are actual
curves which escape every compact set, with variations tending to zero. The result
is exact vanishing, not only a small nonzero endpoint constant.
-/

@[expose] public noncomputable section

open Set Filter Asymptotics
open scoped Topology Real

namespace Complex.PowerSectorLiouvilleGreen

/-- The actual annular sector with its angles continued on an interval of width less
than a full turn. -/
def sector (R A B : ℝ) : Set ℂ :=
  exp '' {w : ℂ | R < Real.exp w.re ∧ A < w.im ∧ w.im < B}

/-- Membership in the annular sector is membership of an actual logarithmic lift. -/
theorem mem_sector_iff (R A B : ℝ) (z : ℂ) :
    z ∈ sector R A B ↔ ∃ w : ℂ,
      (R < Real.exp w.re ∧ A < w.im ∧ w.im < B) ∧ exp w = z := Iff.rfl

/-- Adjacent asymptotic principal domains, excluding their limiting boundary rays.
The principal directions themselves are `alpha*theta+arg(k)/2=pi/2+n*pi`. -/
def AdjacentRayDirections (α : ℝ) (k : ℂ) (θ₁ θ₂ : ℝ) : Prop :=
  ∃ n : ℤ,
    (α * θ₁ + arg k / 2 ∈ Ioo ((n : ℝ) * π - π / 2) ((n : ℝ) * π + π / 2) ∧
      α * θ₂ + arg k / 2 ∈ Ioo (((n : ℝ) + 1) * π - π / 2)
        (((n : ℝ) + 1) * π + π / 2)) ∨
    (α * θ₂ + arg k / 2 ∈ Ioo ((n : ℝ) * π - π / 2) ((n : ℝ) * π + π / 2) ∧
      α * θ₁ + arg k / 2 ∈ Ioo (((n : ℝ) + 1) * π - π / 2)
        (((n : ℝ) + 1) * π + π / 2))

/-- The defining adjacent-domain inequalities in unwrapped phase angle. -/
theorem adjacentRayDirections_iff (α : ℝ) (k : ℂ) (θ₁ θ₂ : ℝ) :
    AdjacentRayDirections α k θ₁ θ₂ ↔ ∃ n : ℤ,
      (α * θ₁ + arg k / 2 ∈ Ioo ((n : ℝ) * π - π / 2) ((n : ℝ) * π + π / 2) ∧
        α * θ₂ + arg k / 2 ∈ Ioo (((n : ℝ) + 1) * π - π / 2)
          (((n : ℝ) + 1) * π + π / 2)) ∨
      (α * θ₂ + arg k / 2 ∈ Ioo ((n : ℝ) * π - π / 2) ((n : ℝ) * π + π / 2) ∧
        α * θ₁ + arg k / 2 ∈ Ioo (((n : ℝ) + 1) * π - π / 2)
          (((n : ℝ) + 1) * π + π / 2)) := Iff.rfl

/-- Analytic annular-sector coefficients with the actual source complex-power limits.
A canonical branch amplitude, phase and control are explicit; no derivative decay is
assumed in place of deriving it from analyticity. -/
structure Data where
  radius : ℝ
  radius_pos : 0 < radius
  lowerAngle : ℝ
  upperAngle : ℝ
  angles_ordered : lowerAngle < upperAngle
  width_lt : upperAngle - lowerAngle < 2 * π
  exponent : ℝ
  perturbationExponent : ℝ
  exponent_pos : 0 < exponent
  perturbationExponent_pos : 0 < perturbationExponent
  leadingCoefficient : ℂ
  leadingCoefficient_ne_zero : leadingCoefficient ≠ 0
  coefficient : ℂ → ℂ
  perturbation : ℂ → ℂ
  amplitude : ℂ → ℂ
  phase : ℂ → ℂ
  control : ℂ → ℂ
  branchData : IsComplexLiouvilleGreenData coefficient perturbation amplitude phase control
    (sector radius lowerAngle upperAngle)
  coefficient_equiv : IsEquivalent
    (comap (fun w : ℂ => Real.exp w.re) atTop ⊓
      𝓟 {w : ℂ | lowerAngle < w.im ∧ w.im < upperAngle})
    (fun w => coefficient (exp w))
    (fun w => leadingCoefficient * exp (((2 * exponent - 2 : ℝ) : ℂ) * w))
  perturbation_bound : IsBigO
    (comap (fun w : ℂ => Real.exp w.re) atTop ⊓
      𝓟 {w : ℂ | lowerAngle < w.im ∧ w.im < upperAngle})
    (fun w => perturbation (exp w))
    (fun w => exp (((exponent - 2 - perturbationExponent : ℝ) : ℂ) * w))

/-- Cauchy estimates for the first two derivatives at the centre of a closed disc. -/
theorem norm_deriv_le_and_norm_deriv_deriv_le {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R))
    (hM : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / R ∧ ‖deriv (deriv f) c‖ ≤ 2 * M / R ^ 2 := by
  have hd : DiffContOnCl ℂ f (Metric.ball c R) := hf.diffContOnCl_ball subset_rfl
  refine ⟨Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd hM, ?_⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hd hM
  rwa [iteratedDeriv_succ, iteratedDeriv_one, Nat.factorial_two, Nat.cast_ofNat] at h

/-- The second derivative of `a ∘ exp`. -/
theorem deriv_deriv_comp_exp {a : ℂ → ℂ} {w : ℂ} (ha : AnalyticAt ℂ a (exp w)) :
    deriv (deriv (fun ζ => a (exp ζ))) w =
      deriv (deriv a) (exp w) * exp w ^ 2 + deriv a (exp w) * exp w := by
  have hev : ∀ᶠ ζ in 𝓝 w, AnalyticAt ℂ a (exp ζ) :=
    continuous_exp.continuousAt.eventually ha.eventually_analyticAt
  have heq : deriv (fun ζ => a (exp ζ)) =ᶠ[𝓝 w] fun ζ => deriv a (exp ζ) * exp ζ := by
    filter_upwards [hev] with ζ hζ
    exact (hζ.differentiableAt.hasDerivAt.comp ζ (hasDerivAt_exp ζ)).deriv
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun ζ => deriv a (exp ζ)) (deriv (deriv a) (exp w) * exp w) w :=
    ha.deriv.differentiableAt.hasDerivAt.comp w (hasDerivAt_exp w)
  have h2 : HasDerivAt (fun ζ => deriv a (exp ζ) * exp ζ)
      (deriv (deriv a) (exp w) * exp w * exp w + deriv a (exp w) * exp w) w :=
    h1.mul (hasDerivAt_exp w)
  rw [h2.deriv]
  ring

/-- If `u ^ 4 * v = 1` with `v ≥ (κ / 2) e^{(2p - 2) x}`, then
`u ≤ max 1 (2 / κ) e^{(1 - p) x / 2}`: the size of a fourth-root amplitude from a lower
bound on its coefficient. -/
private theorem le_max_mul_exp_of_pow_four_mul_eq_one {u v κ p x : ℝ} (hu : 0 ≤ u)
    (hκ : 0 < κ) (huv : u ^ 4 * v = 1) (hv : κ / 2 * Real.exp ((2 * p - 2) * x) ≤ v) :
    u ≤ max 1 (2 / κ) * Real.exp ((1 - p) / 2 * x) := by
  set K := max 1 (2 / κ)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hpos : 0 < κ / 2 * Real.exp ((2 * p - 2) * x) := by positivity
  have h5 : u ^ 4 * (κ / 2 * Real.exp ((2 * p - 2) * x)) ≤ 1 := by
    rw [← huv]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have h6 : (K * Real.exp ((1 - p) / 2 * x)) ^ 4 *
      (κ / 2 * Real.exp ((2 * p - 2) * x)) = K ^ 4 * (κ / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have : Real.exp (((4 : ℕ) : ℝ) * ((1 - p) / 2 * x)) *
        Real.exp ((2 * p - 2) * x) = 1 := by
      rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
    calc _ = K ^ 4 * (κ / 2) * (Real.exp (((4 : ℕ) : ℝ) * ((1 - p) / 2 * x)) *
        Real.exp ((2 * p - 2) * x)) := by ring
      _ = _ := by rw [this, mul_one]
  have h7 : 1 ≤ K ^ 4 * (κ / 2) := by
    have hK2 : 2 / κ ≤ K := le_max_right _ _
    have : K ≤ K ^ 4 := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
    have : 2 / κ * (κ / 2) = 1 := by field_simp
    nlinarith
  have hle : u ^ 4 ≤ (K * Real.exp ((1 - p) / 2 * x)) ^ 4 :=
    le_of_mul_le_mul_right (h5.trans (h7.trans_eq h6.symm)) hpos
  exact (pow_le_pow_iff_left₀ hu (by positivity) (by norm_num)).1 hle

/-- Points of the closed disc of radius `δ` about a point `w` of the closed strip
`A ≤ Im ≤ B` lie in the open strip `L < Im < U` when `δ` is below both margins, have
`T ≤ e^{Re}` when `T ≤ e^{Re w - δ}`, and have real part within `δ` of `Re w`. -/
private theorem mem_strip_of_mem_closedBall {L U A B δ T : ℝ} {w ζ : ℂ}
    (hδ1 : δ < A - L) (hδ2 : δ < U - B) (hstrip : A ≤ w.im ∧ w.im ≤ B)
    (hTw : T ≤ Real.exp (w.re - δ)) (hζ : ζ ∈ Metric.closedBall w δ) :
    (L < ζ.im ∧ ζ.im < U) ∧ T ≤ Real.exp ζ.re ∧ |ζ.re - w.re| ≤ δ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hζ
  have hr := (abs_re_le_norm (ζ - w)).trans hζ
  have hi := (abs_im_le_norm (ζ - w)).trans hζ
  rw [sub_re] at hr
  rw [sub_im] at hi
  rw [abs_le] at hr hi
  exact ⟨⟨by linarith [hstrip.1], by linarith [hstrip.2]⟩,
    hTw.trans (Real.exp_le_exp.2 (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The pointwise estimate of the control density `a ((d₂ - d₁) / e²) - g a²` from the
Cauchy bounds `‖a‖ ≤ Q E`, `‖d₁‖ ≤ Q E / δ`, `‖d₂‖ ≤ 2 Q E / δ²`, the perturbation
bound and `‖e²‖ = e^{2x}`, where `E = e^{(1 - p) x / 2}` and `x ≥ 0`. -/
private theorem norm_control_density_le {a d₁ d₂ g e : ℂ} {Q δ Cg p q x : ℝ}
    (hQ : 0 < Q) (hδ : 0 < δ) (hx : 0 ≤ x)
    (ha : ‖a‖ ≤ Q * Real.exp ((1 - p) / 2 * x))
    (hd₁ : ‖d₁‖ ≤ Q * Real.exp ((1 - p) / 2 * x) / δ)
    (hd₂ : ‖d₂‖ ≤ 2 * (Q * Real.exp ((1 - p) / 2 * x)) / δ ^ 2)
    (hg : ‖g‖ ≤ |Cg| * Real.exp ((p - 2 - q) * x)) (he : ‖e ^ 2‖ = Real.exp (2 * x)) :
    ‖a * ((d₂ - d₁) / e ^ 2) - g * a ^ 2‖ ≤
      Q ^ 2 * (2 / δ ^ 2 + 1 / δ + |Cg|) * Real.exp ((-1 - min p q) * x) := by
  set E := Real.exp ((1 - p) / 2 * x) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hE2a : E ^ 2 / Real.exp (2 * x) ≤ Real.exp ((-1 - min p q) * x) := by
    rw [hEdef, ← Real.exp_nat_mul, ← Real.exp_sub]
    gcongr
    push_cast
    nlinarith [min_le_left p q]
  have hE2b : E ^ 2 * Real.exp ((p - 2 - q) * x) ≤ Real.exp ((-1 - min p q) * x) := by
    rw [hEdef, ← Real.exp_nat_mul, ← Real.exp_add]
    gcongr
    push_cast
    nlinarith [min_le_right p q]
  calc ‖a * ((d₂ - d₁) / e ^ 2) - g * a ^ 2‖
      ≤ ‖a‖ * ((‖d₂‖ + ‖d₁‖) / Real.exp (2 * x)) + ‖g‖ * ‖a‖ ^ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_div, he, norm_pow]
        gcongr
        exact norm_sub_le _ _
    _ ≤ (Q * E) * ((2 * (Q * E) / δ ^ 2 + Q * E / δ) / Real.exp (2 * x)) +
          (|Cg| * Real.exp ((p - 2 - q) * x)) * (Q * E) ^ 2 := by
        gcongr
    _ = Q ^ 2 * (2 / δ ^ 2 + 1 / δ) * (E ^ 2 / Real.exp (2 * x)) +
          Q ^ 2 * |Cg| * (E ^ 2 * Real.exp ((p - 2 - q) * x)) := by
        field_simp
    _ ≤ Q ^ 2 * (2 / δ ^ 2 + 1 / δ) * Real.exp ((-1 - min p q) * x) +
          Q ^ 2 * |Cg| * Real.exp ((-1 - min p q) * x) := by
        gcongr
    _ = _ := by ring

namespace Data

/-- Far out in the full strip of the sector, the points lie in the sector, the
coefficient is at least half its power equivalent, and the perturbation obeys its
power bound. -/
private theorem exists_eventual_strip_bounds (D : Data) :
    ∃ T Cg : ℝ, 1 ≤ T ∧ ∀ ζ : ℂ, ζ ∈ {w : ℂ | D.lowerAngle < w.im ∧ w.im < D.upperAngle} →
      T ≤ Real.exp ζ.re →
      exp ζ ∈ sector D.radius D.lowerAngle D.upperAngle ∧
      ‖D.leadingCoefficient‖ / 2 * Real.exp ((2 * D.exponent - 2) * ζ.re) ≤
        ‖D.coefficient (exp ζ)‖ ∧
      ‖D.perturbation (exp ζ)‖ ≤
        Cg * Real.exp ((D.exponent - 2 - D.perturbationExponent) * ζ.re) := by
  set p := D.exponent
  set q := D.perturbationExponent
  set k := D.leadingCoefficient
  have h1 := D.coefficient_equiv.isLittleO.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨Cg, h2⟩ := D.perturbation_bound.bound
  have hev := h1.and h2
  rw [Filter.eventually_inf_principal, Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨T0, hT0⟩ := hev
  set T := max (max T0 D.radius) 1 + 1
  have hT0T : T0 ≤ T := by
    have := le_max_left T0 D.radius; have := le_max_left (max T0 D.radius) 1; linarith
  have hRT : D.radius < T := by
    have := le_max_right T0 D.radius; have := le_max_left (max T0 D.radius) 1; linarith
  have h1T : 1 ≤ T := by have := le_max_right (max T0 D.radius) 1; linarith
  refine ⟨T, Cg, h1T, fun ζ hζ hT => ?_⟩
  obtain ⟨hc, hg⟩ := hT0 _ (hT0T.trans hT) ζ rfl hζ
  have hnv : ‖k * exp (((2 * p - 2 : ℝ) : ℂ) * ζ)‖ = ‖k‖ * Real.exp ((2 * p - 2) * ζ.re) := by
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  refine ⟨⟨ζ, ⟨hRT.trans_le hT, hζ⟩, rfl⟩, ?_, ?_⟩
  · have := norm_sub_norm_le (k * exp (((2 * p - 2 : ℝ) : ℂ) * ζ)) (D.coefficient (exp ζ))
    rw [norm_sub_rev] at this
    simp only [Pi.sub_apply] at hc
    rw [hnv] at this hc
    linarith
  · rwa [Complex.norm_exp, Complex.re_ofReal_mul] at hg

/-- Cauchy differentiation of the analytic power equivalent gives the actual source
control-density decay on every closed interior subsector.
Olver, Theorem 13.1 proof, (13.02). -/
theorem control_deriv_isBigO (D : Data) {A B : ℝ}
    (hA : D.lowerAngle < A) (hB : B < D.upperAngle) :
    (fun w : ℂ => deriv D.control (exp w))
      =O[comap (fun w : ℂ => Real.exp w.re) atTop ⊓ 𝓟 {w : ℂ | A ≤ w.im ∧ w.im ≤ B}]
        (fun w : ℂ => exp (((-1 - min D.exponent D.perturbationExponent : ℝ) : ℂ) * w)) := by
  set p := D.exponent
  set q := D.perturbationExponent
  set S := {w : ℂ | D.lowerAngle < w.im ∧ w.im < D.upperAngle}
  have hk : 0 < ‖D.leadingCoefficient‖ := norm_pos_iff.2 D.leadingCoefficient_ne_zero
  set δ := min (A - D.lowerAngle) (D.upperAngle - B) / 2 with hδdef
  have hδ : 0 < δ := by
    have := lt_min (sub_pos.2 hA) (sub_pos.2 hB)
    positivity
  have hδ1 : δ < A - D.lowerAngle := by
    have := min_le_left (A - D.lowerAngle) (D.upperAngle - B); linarith
  have hδ2 : δ < D.upperAngle - B := by
    have := min_le_right (A - D.lowerAngle) (D.upperAngle - B); linarith
  obtain ⟨T, Cg, h1T, hgood⟩ := D.exists_eventual_strip_bounds
  set K := max 1 (2 / ‖D.leadingCoefficient‖)
  have hamp : ∀ ζ : ℂ, ζ ∈ S → T ≤ Real.exp ζ.re →
      ‖D.amplitude (exp ζ)‖ ≤ K * Real.exp ((1 - p) / 2 * ζ.re) := fun ζ hζ hT => by
    obtain ⟨hsec, hf, -⟩ := hgood ζ hζ hT
    refine le_max_mul_exp_of_pow_four_mul_eq_one (norm_nonneg _) hk ?_ hf
    rw [← norm_pow, ← norm_mul, D.branchData.amplitude_fourth_mul _ hsec, norm_one]
  set Q := K * Real.exp (|(1 - p) / 2| * δ) with hQdef
  have hQ : 0 < Q := by positivity
  refine IsBigO.of_bound (Q ^ 2 * (2 / δ ^ 2 + 1 / δ + |Cg|)) ?_
  rw [Filter.eventually_inf_principal, Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨T * Real.exp δ, fun b hb w hw hstrip => ?_⟩
  subst hw
  have hTw : T ≤ Real.exp (w.re - δ) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos δ)]
    exact hb
  have hre0 : 0 ≤ w.re := by
    have h := h1T.trans (hTw.trans (Real.exp_le_exp.2 (by linarith : w.re - δ ≤ w.re)))
    rwa [Real.one_le_exp_iff] at h
  have hdisc : ∀ ζ ∈ Metric.closedBall w δ, ζ ∈ S ∧ T ≤ Real.exp ζ.re ∧
      |ζ.re - w.re| ≤ δ := fun ζ hζ => mem_strip_of_mem_closedBall hδ1 hδ2 hstrip hTw hζ
  have hαbound : ∀ ζ ∈ Metric.closedBall w δ,
      ‖D.amplitude (exp ζ)‖ ≤ Q * Real.exp ((1 - p) / 2 * w.re) := by
    intro ζ hζ
    obtain ⟨hS, hT, hd⟩ := hdisc ζ hζ
    refine (hamp ζ hS hT).trans ?_
    rw [hQdef, mul_assoc, ← Real.exp_add]
    gcongr
    have : (1 - p) / 2 * (ζ.re - w.re) ≤ |(1 - p) / 2| * δ := by
      calc (1 - p) / 2 * (ζ.re - w.re) ≤ |(1 - p) / 2 * (ζ.re - w.re)| := le_abs_self _
        _ = |(1 - p) / 2| * |ζ.re - w.re| := abs_mul _ _
        _ ≤ |(1 - p) / 2| * δ := by gcongr
    linarith
  have hαd : DifferentiableOn ℂ (fun ζ => D.amplitude (exp ζ)) (Metric.closedBall w δ) :=
    fun ζ hζ => ((D.branchData.analytic_amplitude _ (hgood ζ (hdisc ζ hζ).1
      (hdisc ζ hζ).2.1).1).differentiableAt.comp ζ differentiableAt_exp).differentiableWithinAt
  obtain ⟨hd1, hd2⟩ := norm_deriv_le_and_norm_deriv_deriv_le hδ hαd
    fun ζ hζ => hαbound ζ (Metric.sphere_subset_closedBall hζ)
  have hw0 : w ∈ Metric.closedBall w δ := Metric.mem_closedBall_self hδ.le
  obtain ⟨hsec, -, hgw⟩ := hgood w (hdisc w hw0).1 (hdisc w hw0).2.1
  have han := D.branchData.analytic_amplitude _ hsec
  have hd1eq : deriv (fun ζ => D.amplitude (exp ζ)) w = deriv D.amplitude (exp w) * exp w :=
    (han.differentiableAt.hasDerivAt.comp w (hasDerivAt_exp w)).deriv
  have hexp : exp w ≠ 0 := exp_ne_zero w
  have hctl : deriv D.control (exp w) = D.amplitude (exp w) *
      ((deriv (deriv (fun ζ => D.amplitude (exp ζ))) w -
        deriv (fun ζ => D.amplitude (exp ζ)) w) / exp w ^ 2) -
      D.perturbation (exp w) * D.amplitude (exp w) ^ 2 := by
    rw [D.branchData.deriv_control _ hsec, deriv_deriv_comp_exp han, hd1eq]
    field_simp
    ring
  have hexpn : ‖exp w ^ 2‖ = Real.exp (2 * w.re) := by
    rw [norm_pow, Complex.norm_exp, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hgw' : ‖D.perturbation (exp w)‖ ≤ |Cg| * Real.exp ((p - 2 - q) * w.re) :=
    hgw.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [hctl, Complex.norm_exp, Complex.re_ofReal_mul]
  exact norm_control_density_le hQ hδ hre0 (hαbound w hw0) hd1 hd2 hgw' hexpn

/-- Adjacent rays are eventually progressive with opposite orientations and admit
actual progressive two-tail joins escaping every fixed circle with variation tending
to zero. The original straight tails are retained exactly.
Olver, Theorem 13.1, construction (13.06). -/
theorem exists_escaping_progressive_joins (D : Data) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo D.lowerAngle D.upperAngle)
    (hθ₂ : θ₂ ∈ Ioo D.lowerAngle D.upperAngle)
    (hadj : AdjacentRayDirections D.exponent D.leadingCoefficient θ₁ θ₂) :
    ∃ (σ R : ℝ) (r : ℕ → ℝ) (γ : ℕ → ℝ → ℂ), (σ = 1 ∨ σ = -1) ∧ D.radius < R ∧
      AntitoneOn (fun t : ℝ => σ * (D.phase (t * exp (I * θ₁))).re) (Ici R) ∧
      MonotoneOn (fun t : ℝ => σ * (D.phase (t * exp (I * θ₂))).re) (Ici R) ∧
      (∀ n, R < r n ∧ (n : ℝ) < r n ∧ Continuous (γ n) ∧
        (∀ T > 0, TauCeti.IsPiecewiseC1On (γ n) (-T) T) ∧
        (∀ t, γ n t ∈ sector D.radius D.lowerAngle D.upperAngle ∧
          (n : ℝ) < ‖γ n t‖) ∧
        (∀ t ≤ -1, γ n t = (-t * r n : ℝ) * exp (I * θ₁)) ∧
        (∀ t ≥ 1, γ n t = (t * r n : ℝ) * exp (I * θ₂)) ∧
        Monotone (fun t => σ * (D.phase (γ n t)).re) ∧
        BoundedVariationOn (D.control ∘ γ n) univ) ∧
      Tendsto (fun n => (eVariationOn (D.control ∘ γ n) univ).toReal) atTop (𝓝 0) := by
  sorry

/-- The canonical relative error, not only its bound, vanishes at the adjacent reference
infinity. Both endpoint normalizations and the actual differential equation are retained.
Olver, Chapter 13, Theorem 13.1. -/
theorem tendsto_error_adjacent_zero (D : Data) {θ₁ θ₂ σ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo D.lowerAngle D.upperAngle)
    (hθ₂ : θ₂ ∈ Ioo D.lowerAngle D.upperAngle)
    (hadj : AdjacentRayDirections D.exponent D.leadingCoefficient θ₁ θ₂)
    (hσ : σ = 1 ∨ σ = -1)
    (hdecay : Tendsto (fun t : ℝ => σ * (D.phase (t * exp (I * θ₁))).re) atTop atBot)
    {W ε : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (sector D.radius D.lowerAngle D.upperAngle))
    (hε : AnalyticOnNhd ℂ ε (sector D.radius D.lowerAngle D.upperAngle))
    (hode : ∀ z ∈ sector D.radius D.lowerAngle D.upperAngle,
      deriv (deriv W) z = (D.coefficient z + D.perturbation z) * W z)
    (hnorm : ∀ z ∈ sector D.radius D.lowerAngle D.upperAngle,
      W z = D.amplitude z * exp (σ * D.phase z) * (1 + ε z))
    (hzero : Tendsto (fun t : ℝ => ε (t * exp (I * θ₁))) atTop (𝓝 0))
    (hdzero : Tendsto (fun t : ℝ => D.amplitude (t * exp (I * θ₁)) ^ 2 *
      deriv ε (t * exp (I * θ₁))) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => ε (t * exp (I * θ₂))) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => D.amplitude (t * exp (I * θ₂)) ^ 2 *
        deriv ε (t * exp (I * θ₂))) atTop (𝓝 0) := by
  sorry

end Data
end Complex.PowerSectorLiouvilleGreen
