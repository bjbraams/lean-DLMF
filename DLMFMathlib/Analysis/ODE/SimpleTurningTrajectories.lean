/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.TurningPointCoordinates
public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Principal trajectories from a simple analytic turning point

Olver, *Asymptotics and Special Functions*, Chapter 13, §11.1,
pp. 503–504, synopsis O-13.08. A principal trajectory is an actual regular
curve along which `f(z) dz²` is negative real. The local analytic Liouville
coordinate gives all three outgoing arcs, and maximal trajectories have no
crossings or regular interior endpoints.
The local construction uses Mathlib's inverse-function theorem and its enumeration
of complex cubic roots of unity (`Complex.isPrimitiveRoot_exp`).
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped Real Topology

namespace Complex.SimpleTurningPoint

/-- The three negative-cubic rays in the analytic Liouville coordinate. -/
def principalRay (j : Fin 3) : ℂ := exp (I * ((2 * (j : ℕ) + 1 : ℕ) : ℂ) * π / 3)

/-- The defining cyclic principal-ray directions. -/
theorem principalRay_def (j : Fin 3) :
    principalRay j = exp (I * ((2 * (j : ℕ) + 1 : ℕ) : ℂ) * π / 3) := rfl

/-- A regular real curve following the negative-real quadratic differential. -/
def IsPrincipalTrajectory (f : ℂ → ℂ) (D : Set ℂ) (γ : ℝ → ℂ) (J : Set ℝ) : Prop :=
  IsOpen J ∧ OrdConnected J ∧ ContDiffOn ℝ 1 γ J ∧
    ∀ t ∈ J, γ t ∈ D ∧ deriv γ t ≠ 0 ∧
      (f (γ t) * deriv γ t ^ 2).im = 0 ∧ (f (γ t) * deriv γ t ^ 2).re < 0

/-- The defining regularity and negative-real tangent conditions. -/
theorem isPrincipalTrajectory_iff (f : ℂ → ℂ) (D : Set ℂ) (γ : ℝ → ℂ) (J : Set ℝ) :
    IsPrincipalTrajectory f D γ J ↔ IsOpen J ∧ OrdConnected J ∧ ContDiffOn ℝ 1 γ J ∧
      ∀ t ∈ J, γ t ∈ D ∧ deriv γ t ≠ 0 ∧
        (f (γ t) * deriv γ t ^ 2).im = 0 ∧ (f (γ t) * deriv γ t ^ 2).re < 0 := Iff.rfl

/-- A connected principal-trajectory image, independent of parametrization. -/
def IsPrincipalTrajectoryImage (f : ℂ → ℂ) (D S : Set ℂ) : Prop :=
  ∃ (γ : ℝ → ℂ) (J : Set ℝ), IsPrincipalTrajectory f D γ J ∧ S = γ '' J

/-- The defining regular parametrization of a trajectory image. -/
theorem isPrincipalTrajectoryImage_iff (f : ℂ → ℂ) (D S : Set ℂ) :
    IsPrincipalTrajectoryImage f D S ↔
      ∃ (γ : ℝ → ℂ) (J : Set ℝ), IsPrincipalTrajectory f D γ J ∧ S = γ '' J := Iff.rfl

/-- A maximal connected principal trajectory in a punctured coefficient domain. -/
def IsMaximalPrincipalTrajectoryImage (f : ℂ → ℂ) (D S : Set ℂ) : Prop :=
  IsPrincipalTrajectoryImage f D S ∧
    ∀ T, IsPrincipalTrajectoryImage f D T → S ⊆ T → T = S

/-- The defining maximality property. -/
theorem isMaximalPrincipalTrajectoryImage_iff (f : ℂ → ℂ) (D S : Set ℂ) :
    IsMaximalPrincipalTrajectoryImage f D S ↔ IsPrincipalTrajectoryImage f D S ∧
      ∀ T, IsPrincipalTrajectoryImage f D T → S ⊆ T → T = S := Iff.rfl

/-- Every principal-ray direction has unit norm. -/
theorem norm_principalRay (j : Fin 3) : ‖principalRay j‖ = 1 := by
  rw [principalRay, norm_exp]
  simp [mul_re]

/-- Cubing a principal-ray direction gives the negative real unit. -/
theorem principalRay_cube (j : Fin 3) : principalRay j ^ 3 = -1 := by
  rw [principalRay, ← exp_nat_mul]
  have he : (3 : ℂ) * (I * ((2 * (j : ℕ) + 1 : ℕ) : ℂ) * π / 3) =
      (j : ℕ) * (2 * π * I) + π * I := by push_cast; ring
  norm_num only [Nat.cast_ofNat]
  rw [he, exp_add, exp_nat_mul, exp_two_pi_mul_I, one_pow, one_mul, exp_pi_mul_I]

/-- The three directions are the rotation of the cubic roots of unity by the first ray. -/
theorem principalRay_eq_mul_exp (j : Fin 3) :
    principalRay j = principalRay 0 * exp (2 * π * I / 3) ^ (j : ℕ) := by
  rw [principalRay, principalRay, ← exp_nat_mul, ← exp_add]
  congr 1
  simp only [Fin.val_zero]
  push_cast
  ring

/-- A complex number has nonpositive real cube exactly when it lies on a principal ray. -/
theorem cube_im_eq_zero_and_re_nonpos_iff (v : ℂ) :
    ((v ^ 3).im = 0 ∧ (v ^ 3).re ≤ 0) ↔
      ∃ j : Fin 3, ∃ t : ℝ, 0 ≤ t ∧ v = t * principalRay j := by
  constructor
  · rintro ⟨hi, hr⟩
    by_cases hv : v = 0
    · exact ⟨0, 0, le_rfl, by simp [hv]⟩
    have ht : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have htC : (‖v‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hreal : v ^ 3 = ((v ^ 3).re : ℂ) := by
      apply Complex.ext <;> simp [hi]
    have hn : ‖v‖ ^ 3 = -(v ^ 3).re := by
      calc
        ‖v‖ ^ 3 = ‖v ^ 3‖ := (norm_pow v 3).symm
        _ = |(v ^ 3).re| := by rw [hreal, norm_real, Real.norm_eq_abs, ofReal_re]
        _ = -(v ^ 3).re := abs_of_nonpos hr
    have hc : v ^ 3 = -(‖v‖ : ℂ) ^ 3 := by
      rw [hreal]
      have hnC := congrArg Complex.ofReal hn
      push_cast at hnC
      linear_combination hnC
    have hr0 : principalRay 0 ≠ 0 := by
      intro h
      have hh := norm_principalRay 0
      rw [h, norm_zero] at hh
      norm_num at hh
    have hq : (v / ((‖v‖ : ℂ) * principalRay 0)) ^ 3 = 1 := by
      rw [div_pow, mul_pow, principalRay_cube, hc]
      field_simp
    -- Mathlib enumerates every cubic root, retaining all three ray branches.
    obtain ⟨i, hi, he⟩ := (isPrimitiveRoot_exp 3 (by norm_num)).eq_pow_of_pow_eq_one hq
    refine ⟨⟨i, hi⟩, ‖v‖, ht.le, ?_⟩
    have he' := (eq_div_iff (mul_ne_zero htC hr0)).mp he
    rw [principalRay_eq_mul_exp]
    dsimp only [Fin.val_mk]
    linear_combination -he'
  · rintro ⟨j, t, ht, rfl⟩
    rw [mul_pow, principalRay_cube]
    rw [← ofReal_pow, mul_neg_one, ← ofReal_neg]
    simp only [ofReal_im, ofReal_re]
    exact ⟨trivial, neg_nonpos.mpr (pow_nonneg ht _)⟩

/-- All three outgoing principal arcs in an actual analytic inverse coordinate. Their
initial directions differ by `2π/3`, and their quadratic-differential tangent values
are exactly `-t`, so no unspecified level curves are hidden in the conclusion.
Olver, Chapter 13, (11.05), synopsis O-13.08. -/
theorem exists_three_principal_arcs {f : ℂ → ℂ} {z₀ d : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hzero : f z₀ = 0) (hne : deriv f z₀ ≠ 0)
    (hd : d ^ 3 = deriv f z₀) :
    ∃ (r : ℝ) (ζ X : ℂ → ℂ), 0 < r ∧
      AnalyticOnNhd ℂ X (Metric.ball 0 r) ∧ X 0 = z₀ ∧
      InjOn X (Metric.ball 0 r) ∧ IsOpen (X '' Metric.ball 0 r) ∧
      AnalyticOnNhd ℂ ζ (X '' Metric.ball 0 r) ∧
      (∀ v ∈ Metric.ball (0 : ℂ) r, ζ (X v) = v ∧
        ζ (X v) * deriv ζ (X v) ^ 2 = f (X v)) ∧
      (∀ j : Fin 3,
        HasDerivAt (fun t : ℝ => X (t * principalRay j)) (principalRay j / d) 0 ∧
        (∀ t ∈ Ioo (0 : ℝ) r,
          f (X (t * principalRay j)) * deriv (fun s : ℝ => X (s * principalRay j)) t ^ 2 =
            -(t : ℂ))) ∧
      (∀ z ∈ X '' Metric.ball (0 : ℂ) r,
        ((ζ z ^ 3).im = 0 ∧ (ζ z ^ 3).re ≤ 0) ↔
          ∃ j : Fin 3, ∃ t ∈ Ico (0 : ℝ) r, z = X (t * principalRay j)) := by
  obtain ⟨ζ, X, hζ, hX, hζzero, hζderiv, hXzero, heq, hright, hleft⟩ :=
    exists_analytic_simpleZero_liouville_coordinate hf hzero hne hd
  have hdne : d ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at hd
    exact hne hd.symm
  have hζne : deriv ζ z₀ ≠ 0 := hζderiv ▸ hdne
  have hXd : deriv X 0 = d⁻¹ := by
    have hh := (hζ.hasStrictDerivAt.to_local_left_inverse hζne hleft).hasDerivAt.deriv
    simpa only [hζzero, hζderiv] using hh
  have hXne : deriv X 0 ≠ 0 := hXd ▸ inv_ne_zero hdne
  have ht : Tendsto X (𝓝 0) (𝓝 z₀) := by
    simpa only [hXzero] using hX.continuousAt.tendsto
  have hall : ∀ᶠ v in 𝓝 (0 : ℂ), AnalyticAt ℂ X v ∧ AnalyticAt ℂ ζ (X v) ∧
      ζ (X v) = v ∧ ζ (X v) * deriv ζ (X v) ^ 2 = f (X v) ∧ deriv X v ≠ 0 := by
    filter_upwards [hX.eventually_analyticAt, ht.eventually hζ.eventually_analyticAt,
      hright, ht.eventually heq, hX.deriv.continuousAt.eventually_ne hXne]
      with v hvX hvζ hvr hve hvn
    exact ⟨hvX, hvζ, hvr, hve, hvn⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall
  have hrightBall (v : ℂ) (hv : v ∈ Metric.ball 0 r) : ζ (X v) = v := (hball hv).2.2.1
  have hXball : AnalyticOnNhd ℂ X (Metric.ball 0 r) := fun v hv => (hball hv).1
  have hζball : AnalyticOnNhd ℂ ζ (X '' Metric.ball 0 r) := by
    rintro z ⟨v, hv, rfl⟩
    exact (hball hv).2.1
  have hopen : IsOpen (X '' Metric.ball 0 r) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨v, hv, rfl⟩
    have hm := ((hball hv).1.hasStrictDerivAt).map_nhds_eq (hball hv).2.2.2.2
    rw [← hm]
    exact Filter.image_mem_map (Metric.isOpen_ball.mem_nhds hv)
  have hprod (v : ℂ) (hv : v ∈ Metric.ball 0 r) :
      deriv ζ (X v) * deriv X v = 1 := by
    have he : (fun y => ζ (X y)) =ᶠ[𝓝 v] id :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hv) fun y hy => hrightBall y hy
    have hh := ((hball hv).2.1.differentiableAt.hasDerivAt.comp v
      (hXball v hv).differentiableAt.hasDerivAt).deriv
    simpa only [Function.comp_def, he.deriv_eq, deriv_id] using hh.symm
  have hmem (j : Fin 3) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) r) :
      (t : ℂ) * principalRay j ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_mul, norm_real,
      Real.norm_of_nonneg ht.1, norm_principalRay, mul_one] using ht.2
  have hcurve (j : Fin 3) (t : ℝ) (ht : (t : ℂ) * principalRay j ∈ Metric.ball 0 r) :
      HasDerivAt (fun s : ℝ => X (s * principalRay j))
        (deriv X ((t : ℂ) * principalRay j) * principalRay j) t := by
    have hline : HasDerivAt (fun s : ℝ => (s : ℂ) * principalRay j) (principalRay j) t := by
      simpa only [id_eq, ofReal_one, one_mul] using
        ((hasDerivAt_id t).ofReal_comp).mul_const (principalRay j)
    exact (hXball _ ht).differentiableAt.hasDerivAt.comp t hline
  refine ⟨r, ζ, X, hr, hXball, hXzero, ?_, hopen, hζball, ?_, ?_, ?_⟩
  · intro v hv w hw he
    rw [← hrightBall v hv, ← hrightBall w hw, he]
  · intro v hv
    exact ⟨hrightBall v hv, (hball hv).2.2.2.1⟩
  · intro j
    refine ⟨?_, ?_⟩
    · have hm : (0 : ℂ) * principalRay j ∈ Metric.ball 0 r := by simpa using hr
      simpa only [ofReal_zero, zero_mul, hXd, div_eq_mul_inv, mul_comm] using hcurve j 0 hm
    · intro t ht
      have hm := hmem j ⟨ht.1.le, ht.2⟩
      rw [(hcurve j t hm).deriv, ← (hball hm).2.2.2.1, hrightBall _ hm]
      calc
        _ = (t : ℂ) * principalRay j ^ 3 *
            (deriv ζ (X (t * principalRay j)) * deriv X (t * principalRay j)) ^ 2 := by ring
        _ = -(t : ℂ) := by rw [hprod _ hm, one_pow, mul_one, principalRay_cube]; ring
  · rintro z ⟨v, hv, rfl⟩
    rw [hrightBall v hv, cube_im_eq_zero_and_re_nonpos_iff]
    constructor
    · rintro ⟨j, t, ht, he⟩
      have hnorm : ‖v‖ = t := by
        rw [he, norm_mul, norm_real, Real.norm_of_nonneg ht, norm_principalRay, mul_one]
      refine ⟨j, t, ⟨ht, ?_⟩, congrArg X he⟩
      simpa only [Metric.mem_ball, dist_zero_right, hnorm] using hv
    · rintro ⟨j, t, ht, he⟩
      refine ⟨j, t, ht.1, ?_⟩
      have hh := congrArg ζ he
      rw [hrightBall v hv, hrightBall _ (hmem j ht)] at hh
      exact hh


/-- Principal trajectories cannot cross themselves, and two maximal trajectories which
meet at an ordinary point coincide. Their only new interior accumulation endpoint is the
turning point. Olver, Chapter 13, §11.1, synopsis O-13.08. -/
theorem principal_trajectories_no_crossing {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hzero : f z₀ = 0) (hsimple : deriv f z₀ ≠ 0)
    (hne : ∀ z ∈ D, z ≠ z₀ → f z ≠ 0) :
    (∀ γ J, IsPrincipalTrajectory f (D \ {z₀}) γ J → InjOn γ J) ∧
      (∀ S T, IsMaximalPrincipalTrajectoryImage f (D \ {z₀}) S →
        IsMaximalPrincipalTrajectoryImage f (D \ {z₀}) T → (S ∩ T).Nonempty → S = T) ∧
      (∀ S, IsMaximalPrincipalTrajectoryImage f (D \ {z₀}) S →
        closure S ∩ D ⊆ S ∪ {z₀}) := by
  sorry

/-- The three outgoing maximal trajectories give actual simply connected cuts, the three
adjacent principal domains, and the normalized analytic branch amplitudes, phases and
control primitives. Other principal components away from the turning point may exist;
only the three incident domains are locally asserted to cover the cut complement.
Olver, Chapter 13, §11.1–11.2, pp. 503–505, synopsis O-13.08. -/
theorem exists_three_principal_branch_domains {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hzero : f z₀ = 0) (hsimple : deriv f z₀ ≠ 0)
    (hne : ∀ z ∈ D, z ≠ z₀ → f z ≠ 0) :
    ∃ (C B P : Fin 3 → Set ℂ) (A Ξ F : Fin 3 → ℂ → ℂ) (κ : Fin 3 → ℂ),
      (∀ j, (C j).Nonempty ∧ IsMaximalPrincipalTrajectoryImage f (D \ {z₀}) (C j) ∧
        z₀ ∈ closure (C j) ∧ B j = D \ closure (C j) ∧ IsOpen (B j) ∧
        IsSimplyConnected (B j) ∧ IsOpen (P j) ∧ IsSimplyConnected (P j) ∧
        (P j).Nonempty ∧ z₀ ∈ closure (P j) ∧ κ j ≠ 0 ∧
        IsComplexLiouvilleGreenData f g (A j) (Ξ j) (F j) (B j) ∧
        Tendsto (Ξ j) (𝓝[B j] z₀) (𝓝 0)) ∧
      (∀ j k, j ≠ k → Disjoint (C j) (C k) ∧ Disjoint (P j) (P k)) ∧
      (∀ j k, P j ⊆ B k) ∧
      (∃ r : ℝ, 0 < r ∧ Metric.ball z₀ r ⊆ D ∧
        Metric.ball z₀ r \ (⋃ j, closure (C j)) ⊆ ⋃ j, P j) ∧
      (∀ j z, z ∈ P j → 0 < (Ξ j z).re ∧
        Ξ (j + 1) z = -Ξ j z ∧ Ξ (j + 2) z = -Ξ j z ∧
        κ (j + 1) * A (j + 1) z = exp (π * I / 6) * (κ j * A j z) ∧
        κ (j + 2) * A (j + 2) z = exp (-π * I / 6) * (κ j * A j z)) := by
  sorry

end Complex.SimpleTurningPoint
