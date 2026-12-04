/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.TurningPointCoordinates
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Confining bound states and differentiated power-tail potentials

Olver, *Asymptotics and Special Functions*, Chapter 13, §9,
(9.02)–(9.04) and §9.4, pp. 497–501. The source proves
an additive O(1/u) action error. For a varying potential this is not automatically
O(1/n); the latter synopsis strengthening is kept for separate review.
-/

@[expose] public noncomputable section
open Filter Set MeasureTheory Asymptotics
open scoped Topology
namespace ODE.ConfiningPotential

/-- The four differentiated power-tail conditions at each infinity.
Olver, Chapter 13, (9.03)–(9.04), pp. 497–498. -/
structure HasDifferentiatedPowerTails (q : ℝ → ℝ) (k₁ α₁ k₂ α₂ : ℝ) : Prop where
  contDiff : ContDiff ℝ 3 q
  positive_constants : 0 < k₁ ∧ 0 < α₁ ∧ 0 < k₂ ∧ 0 < α₂
  positive_value : q ~[atTop] (fun x : ℝ => k₁ * x ^ α₁)
  positive_derivative : deriv q ~[atTop] (fun x : ℝ => α₁ * k₁ * x ^ (α₁ - 1))
  positive_second : iteratedDeriv 2 q =O[atTop] (fun x : ℝ => x ^ (α₁ - 2))
  positive_third : iteratedDeriv 3 q =O[atTop] (fun x : ℝ => x ^ (α₁ - 3))
  negative_value : q ~[atBot] (fun x : ℝ => k₂ * (-x) ^ α₂)
  negative_derivative : deriv q ~[atBot] (fun x : ℝ => -α₂ * k₂ * (-x) ^ (α₂ - 1))
  negative_second : iteratedDeriv 2 q =O[atBot] (fun x : ℝ => (-x) ^ (α₂ - 2))
  negative_third : iteratedDeriv 3 q =O[atBot] (fun x : ℝ => (-x) ^ (α₂ - 3))

/-- A nontrivial classical solution vanishes at both real infinities.
Olver, Chapter 13, (9.02), p. 497. -/
def IsBoundState (q : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ w : ℝ → ℝ, ContDiff ℝ 2 w ∧ w ≠ 0 ∧
    (∀ x : ℝ, iteratedDeriv 2 w x = (q x - u ^ 2) * w x) ∧
      Tendsto w atTop (𝓝 0) ∧ Tendsto w atBot (𝓝 0)

/-- The leftmost real turning root, used only at energies with two roots. -/
def leftTurningRoot (q : ℝ → ℝ) (u : ℝ) : ℝ := sInf {x | q x = u ^ 2}

/-- The rightmost real turning root, used only at energies with two roots. -/
def rightTurningRoot (q : ℝ → ℝ) (u : ℝ) : ℝ := sSup {x | q x = u ^ 2}

/-- The classical action between both turning roots. Olver, Chapter 13, §9.4. -/
def action (q : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x in leftTurningRoot q u..rightTurningRoot q u, Real.sqrt (u ^ 2 - q x)

/-- The removable first divided difference q(x)-q(r) over x-r. -/
def turningFactor (q : ℝ → ℝ) (r x : ℝ) : ℝ :=
  ∫ t : ℝ in 0..1, deriv q (r + t * (x - r))

/-- The actual Airy control density in the original variable, on the half-line
containing a positively oriented turning root. Olver, Chapter 13, §9.3. -/
def controlDensity (q : ℝ → ℝ) (r x : ℝ) : ℝ :=
  ‖ODE.RealTurningPoint.perturbation (turningFactor q r) (fun _ => 0) r x‖ /
    Real.sqrt |ODE.RealTurningPoint.coordinate (turningFactor q r) r x| *
      Real.sqrt (ODE.RealTurningPoint.scale (turningFactor q r) r x)

/-- The sum of the two computed half-line control variations. -/
def controlVariation (q : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), controlDensity q (rightTurningRoot q u) x +
    controlDensity (fun t => q (-t)) (-leftTurningRoot q u) x

/-- The bound-state equation and its two vanishing boundary conditions. -/
theorem isBoundState_iff (q : ℝ → ℝ) (u : ℝ) : IsBoundState q u ↔
    ∃ w : ℝ → ℝ, ContDiff ℝ 2 w ∧ w ≠ 0 ∧
      (∀ x : ℝ, iteratedDeriv 2 w x = (q x - u ^ 2) * w x) ∧
        Tendsto w atTop (𝓝 0) ∧ Tendsto w atBot (𝓝 0) := Iff.rfl

/-- The defining least turning root. -/
theorem leftTurningRoot_def (q : ℝ → ℝ) (u : ℝ) :
    leftTurningRoot q u = sInf {x | q x = u ^ 2} := rfl

/-- The defining greatest turning root. -/
theorem rightTurningRoot_def (q : ℝ → ℝ) (u : ℝ) :
    rightTurningRoot q u = sSup {x | q x = u ^ 2} := rfl

/-- The defining action integral. -/
theorem action_def (q : ℝ → ℝ) (u : ℝ) : action q u =
    ∫ x in leftTurningRoot q u..rightTurningRoot q u, Real.sqrt (u ^ 2 - q x) := rfl

/-- The defining nonsingular divided difference. -/
theorem turningFactor_def (q : ℝ → ℝ) (r x : ℝ) : turningFactor q r x =
    ∫ t : ℝ in 0..1, deriv q (r + t * (x - r)) := rfl

/-- The defining computed control density. -/
theorem controlDensity_def (q : ℝ → ℝ) (r x : ℝ) : controlDensity q r x =
    ‖ODE.RealTurningPoint.perturbation (turningFactor q r) (fun _ => 0) r x‖ /
      Real.sqrt |ODE.RealTurningPoint.coordinate (turningFactor q r) r x| *
        Real.sqrt (ODE.RealTurningPoint.scale (turningFactor q r) r x) := rfl

/-- The defining total half-line variation. -/
theorem controlVariation_def (q : ℝ → ℝ) (u : ℝ) : controlVariation q u =
    ∫ x in Ioi (0 : ℝ), controlDensity q (rightTurningRoot q u) x +
      controlDensity (fun t => q (-t)) (-leftTurningRoot q u) x := rfl

/-- A function asymptotically equivalent to an eventually positive real function is eventually
positive. -/
theorem eventually_pos_of_isEquivalent {α : Type*} {l : Filter α} {f g : α → ℝ}
    (h : f ~[l] g) (hg : ∀ᶠ x in l, 0 < g x) : ∀ᶠ x in l, 0 < f x := by
  filter_upwards [h.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2), hg] with x hx hgx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgx, Pi.sub_apply] at hx
  linarith [(abs_le.mp hx).1]

/-- Under the differentiated power tails, the potential is eventually strictly increasing at
`+∞`, eventually strictly decreasing at `-∞`, and tends to `+∞` at both ends. -/
theorem exists_tail_monotone {q : ℝ → ℝ} {k₁ α₁ k₂ α₂ : ℝ}
    (hq : HasDifferentiatedPowerTails q k₁ α₁ k₂ α₂) :
    ∃ X : ℝ, 0 < X ∧ StrictMonoOn q (Ici X) ∧ StrictAntiOn q (Iic (-X)) ∧
      Tendsto q atTop atTop ∧ Tendsto q atBot atTop := by
  obtain ⟨hk₁, hα₁, hk₂, hα₂⟩ := hq.positive_constants
  have hc : Continuous q := hq.contDiff.continuous
  have htop := eventually_pos_of_isEquivalent hq.positive_derivative
    (by filter_upwards [eventually_gt_atTop 0] with x hx
        exact mul_pos (mul_pos hα₁ hk₁) (Real.rpow_pos_of_pos hx _))
  have hbot := eventually_pos_of_isEquivalent hq.negative_derivative.neg
    (by filter_upwards [eventually_lt_atBot 0] with x hx
        have : 0 < (-x) ^ (α₂ - 1) := Real.rpow_pos_of_pos (neg_pos.mpr hx) _
        nlinarith [mul_pos hα₂ hk₂])
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp htop
  obtain ⟨X₂, hX₂⟩ := eventually_atBot.mp hbot
  refine ⟨max 1 (max X₁ (-X₂)), by positivity, ?_, ?_, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    exact hX₁ x ((le_max_left _ _).trans (le_max_right _ _) |>.trans hx.le)
  · refine strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn fun x hx => ?_
    rw [interior_Iic] at hx
    have : x ≤ X₂ := by
      have := (le_max_right X₁ (-X₂)).trans (le_max_right 1 _)
      linarith [mem_Iio.mp hx]
    exact neg_pos.mp (hX₂ x this)
  · exact hq.positive_value.symm.tendsto_atTop
      (((tendsto_rpow_atTop hα₁).const_mul_atTop hk₁))
  · exact hq.negative_value.symm.tendsto_atTop
      (((tendsto_rpow_atTop hα₂).comp tendsto_neg_atBot_atTop).const_mul_atTop hk₂)

/-- Exactly two real turning roots exist at every sufficiently large energy.
Olver, Chapter 13, §9.2, pp. 497–498. -/
theorem exists_large_turning_root_spec {q : ℝ → ℝ} {k₁ α₁ k₂ α₂ : ℝ}
    (hq : HasDifferentiatedPowerTails q k₁ α₁ k₂ α₂) :
    ∃ U : ℝ, 0 < U ∧ ∀ u : ℝ, U ≤ u →
      leftTurningRoot q u < 0 ∧ 0 < rightTurningRoot q u ∧
      (∀ x : ℝ, q x = u ^ 2 ↔ x = leftTurningRoot q u ∨ x = rightTurningRoot q u) ∧
      (∀ x ∈ Ioo (leftTurningRoot q u) (rightTurningRoot q u), q x < u ^ 2) := by
  obtain ⟨X, hX, hmono, hanti, htop, hbot⟩ := exists_tail_monotone hq
  have hc : Continuous q := hq.contDiff.continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -X) (b := X)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|C| + 1, by positivity, fun u hu => ?_⟩
  have hu2 : C < u ^ 2 := by nlinarith [le_abs_self C, abs_nonneg C]
  have hmid : ∀ x ∈ Icc (-X) X, q x < u ^ 2 := fun x hx =>
    ((le_abs_self _).trans (hC x hx)).trans_lt hu2
  obtain ⟨Y, hY, hXY⟩ :=
    ((htop.eventually_gt_atTop (u ^ 2)).and (eventually_ge_atTop X)).exists
  obtain ⟨R, hR, hqR⟩ := intermediate_value_Icc hXY hc.continuousOn
    ⟨(hmid X ⟨by linarith, le_rfl⟩).le, hY.le⟩
  have hXR : X < R := lt_of_le_of_ne hR.1 fun h => (hmid X ⟨by linarith, le_rfl⟩).ne (h ▸ hqR)
  obtain ⟨Y', hY', hXY'⟩ :=
    ((hbot.eventually_gt_atTop (u ^ 2)).and (eventually_le_atBot (-X))).exists
  obtain ⟨L, hL, hqL⟩ := intermediate_value_Icc' hXY' hc.continuousOn
    ⟨(hmid (-X) ⟨le_rfl, by linarith⟩).le, hY'.le⟩
  have hLX : L < -X := lt_of_le_of_ne hL.2 fun h =>
    (hmid (-X) ⟨le_rfl, by linarith⟩).ne (h ▸ hqL)
  have hroot : ∀ x : ℝ, q x = u ^ 2 ↔ x = L ∨ x = R := by
    refine fun x => ⟨fun hx => ?_, fun hx => hx.elim (· ▸ hqL) (· ▸ hqR)⟩
    rcases le_or_gt X x with h | h
    · exact Or.inr (hmono.injOn h hR.1 (hx.trans hqR.symm))
    rcases le_or_gt x (-X) with h' | h'
    · exact Or.inl (hanti.injOn h' hL.2 (hx.trans hqL.symm))
    · exact absurd hx (hmid x ⟨h'.le, h.le⟩).ne
  have hset : {x | q x = u ^ 2} = {L, R} := by
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, hroot]
  have hLR : L < R := by linarith
  have hleft : leftTurningRoot q u = L := by
    rw [leftTurningRoot_def, hset, csInf_pair, min_eq_left hLR.le]
  have hright : rightTurningRoot q u = R := by
    rw [rightTurningRoot_def, hset, csSup_pair, max_eq_right hLR.le]
  rw [hleft, hright]
  refine ⟨by linarith, by linarith, hroot, fun x hx => ?_⟩
  rcases le_or_gt X x with h | h
  · exact hqR ▸ hmono h hR.1 hx.2
  rcases le_or_gt x (-X) with h' | h'
  · exact hqL ▸ hanti hL.2 h' hx.1
  · exact hmid x ⟨h'.le, h.le⟩

/-- A positive branch `f` of solutions of `q (f u) = u ^ 2` of a continuous `q` tends to
`+∞`. -/
theorem tendsto_atTop_of_eventually_eq_sq {q f : ℝ → ℝ} (hq : Continuous q)
    (hf : ∀ᶠ u in atTop, 0 < f u ∧ q (f u) = u ^ 2) : Tendsto f atTop atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := B)).exists_bound_of_continuousOn
    hq.continuousOn
  filter_upwards [hf, (tendsto_pow_atTop two_ne_zero).eventually_gt_atTop C] with u hu hCu
  by_contra h
  have := (le_abs_self _).trans (hC (f u) ⟨hu.1.le, (not_le.mp h).le⟩)
  rw [hu.2] at this
  linarith

/-- Inversion of a power equivalent: if `q x ~ k x ^ α` at `+∞` and `f → +∞` solves
`q (f u) = u ^ 2`, then `f u ~ (u ^ 2 / k) ^ (1 / α)`. -/
theorem isEquivalent_of_eventually_eq_sq {q f : ℝ → ℝ} {k α : ℝ} (hk : 0 < k) (hα : 0 < α)
    (hq : q ~[atTop] fun x => k * x ^ α) (hf : Tendsto f atTop atTop)
    (heq : ∀ᶠ u in atTop, q (f u) = u ^ 2) :
    f ~[atTop] fun u => (u ^ 2 / k) ^ (1 / α) := by
  have h1 : (fun u => u ^ 2) ~[atTop] fun u => k * f u ^ α :=
    (hq.comp_tendsto hf).congr_left heq
  have h2 : (fun u => f u ^ α) ~[atTop] fun u => u ^ 2 / k := by
    have := h1.symm.mul (IsEquivalent.refl (u := fun _ => k⁻¹))
    refine (this.congr_left (Eventually.of_forall fun u => ?_)).congr_right
      (Eventually.of_forall fun u => ?_)
    · simp only [Pi.mul_apply]
      field_simp
    · simp only [Pi.mul_apply, div_eq_mul_inv]
  have h3 := h2.rpow (r := 1 / α) (fun u => by positivity)
  refine h3.congr_left ?_
  filter_upwards [hf.eventually_gt_atTop 0] with u hu
  simp only [Pi.pow_apply]
  rw [← Real.rpow_mul hu.le, mul_one_div_cancel hα.ne', Real.rpow_one]

/-- Both turning-root leading equivalents. Olver, Chapter 13, §9.2, p. 498. -/
theorem turning_roots_isEquivalent {q : ℝ → ℝ} {k₁ α₁ k₂ α₂ : ℝ}
    (hq : HasDifferentiatedPowerTails q k₁ α₁ k₂ α₂) :
    leftTurningRoot q ~[atTop] (fun u : ℝ => -((u ^ 2 / k₂) ^ (1 / α₂))) ∧
      rightTurningRoot q ~[atTop] (fun u : ℝ => (u ^ 2 / k₁) ^ (1 / α₁)) := by
  obtain ⟨hk₁, hα₁, hk₂, hα₂⟩ := hq.positive_constants
  have hc : Continuous q := hq.contDiff.continuous
  obtain ⟨U, -, hU⟩ := exists_large_turning_root_spec hq
  have hspec := eventually_atTop.mpr ⟨U, hU⟩
  have hR : ∀ᶠ u in atTop, 0 < rightTurningRoot q u ∧ q (rightTurningRoot q u) = u ^ 2 :=
    hspec.mono fun u hu => ⟨hu.2.1, (hu.2.2.1 _).mpr (Or.inr rfl)⟩
  have hL : ∀ᶠ u in atTop, 0 < -leftTurningRoot q u ∧
      (fun x => q (-x)) (-leftTurningRoot q u) = u ^ 2 :=
    hspec.mono fun u hu => ⟨neg_pos.mpr hu.1, by
      simpa only [neg_neg] using (hu.2.2.1 _).mpr (Or.inl rfl)⟩
  have hneg : (fun x => q (-x)) ~[atTop] fun x => k₂ * x ^ α₂ := by
    simpa only [Function.comp_def, neg_neg] using
      hq.negative_value.comp_tendsto tendsto_neg_atTop_atBot
  refine ⟨?_, isEquivalent_of_eventually_eq_sq hk₁ hα₁ hq.positive_value
    (tendsto_atTop_of_eventually_eq_sq hc hR) (hR.mono fun u hu => hu.2)⟩
  simpa only [neg_neg] using (isEquivalent_of_eventually_eq_sq hk₂ hα₂ hneg
    (tendsto_atTop_of_eventually_eq_sq (hc.comp continuous_neg) hL)
    (hL.mono fun u hu => hu.2)).neg

/-- The source's differentiated tail assumptions make both Airy controls
integrable with total size O(1/u). Olver, Chapter 13, §9.3, pp. 498–500. -/
theorem exists_controlVariation_le {q : ℝ → ℝ} {k₁ α₁ k₂ α₂ : ℝ}
    (hq : HasDifferentiatedPowerTails q k₁ α₁ k₂ α₂) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ ∀ u : ℝ, U ≤ u →
      IntegrableOn (controlDensity q (rightTurningRoot q u)) (Ioi 0) ∧
      IntegrableOn (controlDensity (fun t => q (-t)) (-leftTurningRoot q u)) (Ioi 0) ∧
      controlVariation q u ≤ C / u := by
  sorry

/-- A function whose second derivative is nonnegative on `[X, ∞)` lies above its tangent line
at any `T ≥ X`, to the right of `T`. -/
theorem add_mul_sub_le_of_deriv2_nonneg {f f' f'' : ℝ → ℝ} {X T t : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x, X ≤ x → 0 ≤ f'' x) (hT : X ≤ T) (ht : T ≤ t) :
    f T + f' T * (t - T) ≤ f t := by
  have hmono : MonotoneOn f' (Ici X) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici X)
      (fun x _ => (hf' x).continuousAt.continuousWithinAt)
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hf' x).deriv]
    exact h2 x (le_of_lt hx)
  have hd : ∀ x, HasDerivAt (fun s => f s - f' T * s) (f' x - f' T) x := fun x => by
    simpa using (hf x).fun_sub ((hasDerivAt_id x).const_mul (f' T))
  have hg : MonotoneOn (fun s => f s - f' T * s) (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv, sub_nonneg]
    exact hmono (mem_Ici.mpr hT) (mem_Ici.mpr (hT.trans (le_of_lt hx))) (le_of_lt hx)
  have := hg self_mem_Ici (mem_Ici.mpr ht) ht
  simp only at this
  linarith

/-- A nonnegative function with nonnegative second derivative on `[X, ∞)` and a positive
derivative at some `T ≥ X` is eventually at least `1`. -/
theorem eventually_one_le_of_deriv_pos {f f' f'' : ℝ → ℝ} {X T : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x, X ≤ x → 0 ≤ f'' x) (hf0 : ∀ x, 0 ≤ f x) (hT : X ≤ T) (hpos : 0 < f' T) :
    ∀ᶠ t in atTop, 1 ≤ f t := by
  filter_upwards [eventually_ge_atTop (T + 1 / f' T)] with t ht
  have hTt : T ≤ t := by
    have : 0 < 1 / f' T := by positivity
    linarith
  have h := add_mul_sub_le_of_deriv2_nonneg hf hf' h2 hT hTt
  have : 1 ≤ f' T * (t - T) := by
    rw [← div_le_iff₀' hpos]
    linarith
  linarith [hf0 T]

/-- If `0 ≤ g ≤ f''` on `[X, ∞)` and `f' ≤ 0` there, then `g` is integrable on `(X, ∞)`. -/
theorem integrableOn_Ioi_of_le_deriv2 {f' f'' g : ℝ → ℝ} {X : ℝ}
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'') (hg : Continuous g)
    (hg0 : ∀ x, X ≤ x → 0 ≤ g x) (hgf : ∀ x, X ≤ x → g x ≤ f'' x)
    (hneg : ∀ x, X ≤ x → f' x ≤ 0) : IntegrableOn g (Ioi X) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (-f' X) X
    (fun i => hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id ?_
  filter_upwards [eventually_ge_atTop X] with i hi
  have hFTC : ∫ x in X..i, f'' x = f' i - f' X :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf' x)
      (hf''.intervalIntegrable _ _)
  calc ∫ x in X..id i, ‖g x‖ ≤ ∫ x in X..i, f'' x :=
        intervalIntegral.integral_mono_on hi (hg.norm.intervalIntegrable _ _)
          (hf''.intervalIntegrable _ _) fun x hx => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x hx.1)]
            exact hgf x hx.1
    _ ≤ -f' X := by rw [hFTC]; linarith [hneg i hi]

/-- A nonnegative function with nonnegative second derivative on `[X, ∞)` that is integrable
on `(X, ∞)` tends to zero at `+∞`. -/
theorem tendsto_zero_of_integrableOn_of_deriv2_nonneg {f f' f'' : ℝ → ℝ} {X : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x, X ≤ x → 0 ≤ f'' x) (hf0 : ∀ x, 0 ≤ f x) (hint : IntegrableOn f (Ioi X)) :
    Tendsto f atTop (𝓝 0) := by
  have hc' : Continuous f' := continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt
  have hneg : ∀ T, X ≤ T → f' T ≤ 0 := by
    intro T hT
    by_contra hpos
    obtain ⟨S, hS⟩ := eventually_atTop.mp
      (eventually_one_le_of_deriv_pos hf hf' h2 hf0 hT (not_le.mp hpos))
    have h1 : IntegrableOn (fun _ => (1 : ℝ)) (Ioi (max S X)) :=
      Integrable.mono' (hint.mono_set (Ioi_subset_Ioi (le_max_right S X)))
        aestronglyMeasurable_const
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
          rw [norm_one]
          exact hS x ((le_max_left S X).trans (le_of_lt hx))))
    rw [integrableOn_const_iff] at h1
    simp at h1
  refine tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => hf x) ?_ hint
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (f X) X
    (fun i => hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id ?_
  filter_upwards [eventually_ge_atTop X] with i hi
  have hFTC : ∫ x in X..i, f' x = f i - f X :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hc'.intervalIntegrable _ _)
  have : ∫ x in X..id i, ‖f' x‖ = -∫ x in X..i, f' x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [id, uIcc_of_le hi] at hx
    simp only [Real.norm_eq_abs, abs_of_nonpos (hneg x hx.1)]
  rw [this, hFTC]
  linarith [hf0 i]

/-- For a `C²` solution of `w'' = p w` with `p ≥ 1` on `[X, ∞)`, decay at `+∞` is equivalent
to square integrability on `(X, ∞)`. -/
theorem tendsto_zero_iff_integrableOn_sq {w p : ℝ → ℝ} {X : ℝ} (hw : ContDiff ℝ 2 w)
    (hode : ∀ x, iteratedDeriv 2 w x = p x * w x) (hp : ∀ x, X ≤ x → 1 ≤ p x) :
    Tendsto w atTop (𝓝 0) ↔ IntegrableOn (fun x => w x ^ 2) (Ioi X) := by
  obtain ⟨hdw, -, hw'⟩ := (contDiff_succ_iff_deriv (n := 1)).mp hw
  have hd2 : ∀ x, HasDerivAt (deriv w) (iteratedDeriv 2 w x) x := fun x => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hw'.differentiable one_ne_zero x).hasDerivAt
  have hf : ∀ x, HasDerivAt (fun x => w x ^ 2) (2 * w x * deriv w x) x := fun x => by
    simpa using ((hdw x).hasDerivAt).fun_pow 2
  have hf' : ∀ x, HasDerivAt (fun x => 2 * w x * deriv w x)
      (2 * deriv w x ^ 2 + 2 * w x * iteratedDeriv 2 w x) x := fun x => by
    convert (((hdw x).hasDerivAt).const_mul 2).mul (hd2 x) using 1
    ring
  have hle : ∀ x, X ≤ x → w x ^ 2 ≤ 2 * deriv w x ^ 2 + 2 * w x * iteratedDeriv 2 w x :=
    fun x hx => by
      rw [hode x]
      nlinarith [hp x hx, sq_nonneg (deriv w x), sq_nonneg (w x)]
  have hcont'' : Continuous fun x => 2 * deriv w x ^ 2 + 2 * w x * iteratedDeriv 2 w x := by
    have := hw'.continuous
    fun_prop
  constructor
  · intro h
    have h0 : Tendsto (fun x => w x ^ 2) atTop (𝓝 0) := by simpa using h.pow 2
    refine integrableOn_Ioi_of_le_deriv2 hf' hcont'' (hw.continuous.pow 2)
      (fun x _ => sq_nonneg _) hle fun T hT => ?_
    by_contra hpos
    obtain ⟨S, hS⟩ := eventually_atTop.mp ((eventually_one_le_of_deriv_pos hf hf'
      (fun x hx => (sq_nonneg _).trans (hle x hx)) (fun x => sq_nonneg _) hT
      (not_le.mp hpos)).and (h0.eventually (gt_mem_nhds one_pos)))
    exact (hS S le_rfl).1.not_gt (hS S le_rfl).2
  · intro h
    have h0 := tendsto_zero_of_integrableOn_of_deriv2_nonneg hf hf'
      (fun x hx => (sq_nonneg _).trans (hle x hx)) (fun x => sq_nonneg _) h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.sqrt_sq_eq_abs] using h0.sqrt

/-- Classical two-end decay and the L2 bound-state condition agree.
Olver, Chapter 13, §9, pp. 497–501. -/
theorem isBoundState_iff_exists_memLp {q : ℝ → ℝ} {k₁ α₁ k₂ α₂ : ℝ}
    (hq : HasDifferentiatedPowerTails q k₁ α₁ k₂ α₂) (u : ℝ) :
    IsBoundState q u ↔ ∃ w : ℝ → ℝ, ContDiff ℝ 2 w ∧ w ≠ 0 ∧
      (∀ x : ℝ, iteratedDeriv 2 w x = (q x - u ^ 2) * w x) ∧ MemLp w 2 volume := by
  obtain ⟨-, -, -, -, htop, hbot⟩ := exists_tail_monotone hq
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (u ^ 2 + 1))
  obtain ⟨X₂, hX₂⟩ := eventually_atBot.mp (hbot.eventually_ge_atTop (u ^ 2 + 1))
  rw [isBoundState_iff]
  refine exists_congr fun w => and_congr_right fun hw => and_congr_right fun _ =>
    and_congr_right fun hode => ?_
  have hright := tendsto_zero_iff_integrableOn_sq hw hode
    (fun x hx => by linarith [hX₁ x hx])
  have hleft := tendsto_zero_iff_integrableOn_sq (w := fun x => w (-x))
    (p := fun x => q (-x) - u ^ 2) (X := -X₂) (hw.comp contDiff_neg)
    (fun x => by rw [iteratedDeriv_comp_neg, hode]; simp)
    (fun x hx => by linarith [hX₂ (-x) (by linarith)])
  have hbot' : Tendsto (fun x => w (-x)) atTop (𝓝 0) ↔ Tendsto w atBot (𝓝 0) :=
    ⟨fun h => by simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop,
      fun h => h.comp tendsto_neg_atTop_atBot⟩
  have hint : IntegrableOn (fun x => w (-x) ^ 2) (Ioi (-X₂)) ↔
      IntegrableOn (fun x => w x ^ 2) (Iio X₂) :=
    ⟨fun h => by simpa using h.comp_neg_Iio (c := X₂),
      fun h => (by simpa using h : IntegrableOn (fun x => w x ^ 2) (Iio (- -X₂))).comp_neg_Ioi⟩
  rw [memLp_two_iff_integrable_sq hw.continuous.aestronglyMeasurable, hright, ← hbot', hleft,
    hint, and_comm]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine integrableOn_univ.mp (((h₁.union ((hw.continuous.pow 2).integrableOn_Icc
      (a := X₂) (b := X₁))).union h₂).mono_set fun x _ => ?_)
    rcases lt_or_ge x X₂ with h | h
    · exact Or.inl (Or.inl h)
    rcases le_or_gt x X₁ with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr h'
  · exact fun h => ⟨h.integrableOn, h.integrableOn⟩

/-- The large positive bound-state parameters form a simple unbounded sequence.
No assertion about the first global spectral index is built into the enumeration.
Olver, Chapter 13, §9, pp. 497–501. -/
theorem exists_boundState_enumeration {q : ℝ → ℝ} {k₁ α₁ k₂ α₂ : ℝ}
    (hq : HasDifferentiatedPowerTails q k₁ α₁ k₂ α₂) :
    ∃ U : ℝ, 0 < U ∧ ∃ u : ℕ → ℝ, StrictMono u ∧ Tendsto u atTop atTop ∧
      (∀ n : ℕ, U < u n) ∧
      ∀ v : ℝ, U < v → (IsBoundState q v ↔ ∃ n : ℕ, u n = v) := by
  sorry

/-- The source's action quantization error is O(1/u).
Olver, Chapter 13, §9.4, p. 500. The index labels the large phase sequence;
it is not assigned to the first global eigenvalue. -/
theorem exists_action_quantization_bound {q : ℝ → ℝ} {k₁ α₁ k₂ α₂ : ℝ}
    (hq : HasDifferentiatedPowerTails q k₁ α₁ k₂ α₂) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ ∀ u : ℝ, U ≤ u → IsBoundState q u →
      ∃ n : ℕ, 1 ≤ n ∧ |action q u - ((n : ℝ) + 1 / 2) * Real.pi| ≤ C / u := by
  sorry

end ODE.ConfiningPotential
