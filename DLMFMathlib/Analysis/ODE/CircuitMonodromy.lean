/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.LinearODEContinuation
import DLMFMathlib.Analysis.ODE.BallInitialValue
import DLMFMathlib.Analysis.ODE.FrobeniusExistence
import DLMFMathlib.Analysis.ODE.FrobeniusMajorants
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Circuit monodromy of a scalar second-order differential equation

Olver, *Asymptotics and Special Functions*, Chapter 13, §2,
pp. 480–482, synopsis O-13.01. The logarithmic universal cover makes an
actual positive circuit the translation w -> w+2*pi*i. Single-valued analytic
coefficients on the punctured disc are essential hypotheses.

Jet uniqueness on the logarithmic half-plane gives `exists_circuit_representation`,
the integer deck action in any fundamental basis. Cayley–Hamilton then gives
`liftedSolution_second_circuit` for every lifted solution. A cover by discs through the
initial point gives `exists_normalized_lifted_basis` by gluing ordinary solutions.
Normalized local Frobenius factors give `exists_regularSingular_diagonalization` by
comparison with any supplied lifted fundamental basis. The convergent resonant recursion
gives `exists_regularSingular_resonant_triangularization` for integral exponent gaps.
-/

@[expose] public noncomputable section
open Set Filter Matrix Polynomial Metric
open scoped Topology
namespace Complex.CircuitMonodromy

/-- The universal cover of a punctured disc of radius R. -/
def logDomain (R : ℝ) : Set ℂ := {w | Real.exp w.re < R}

/-- The lifted differential equation for y(w)=Y(exp(w)).
Olver, Chapter 13, §2, pp. 480–482. -/
def IsLiftedSolution (p q : ℂ → ℂ) (R : ℝ) (y : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ y (logDomain R) ∧ ∀ w ∈ logDomain R,
    iteratedDeriv 2 y w + (exp w * p (exp w) - 1) * deriv y w +
      exp (2 * w) * q (exp w) * y w = 0

/-- The fundamental matrix has solution columns and logarithmic derivatives. -/
def fundamentalMatrix (F : Fin 2 → ℂ → ℂ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![F 0 w, F 1 w; deriv (F 0) w, deriv (F 1) w]

/-- The actual one-circuit change matrix in the basis at w0.
Olver, Chapter 13, §2. Applications require a nonzero fundamental determinant. -/
def circuitMatrix (F : Fin 2 → ℂ → ℂ) (w₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (fundamentalMatrix F w₀)⁻¹ * fundamentalMatrix F (w₀ + 2 * Real.pi * I)

/-- Membership in the logarithmic covering domain. -/
theorem mem_logDomain_iff (R : ℝ) (w : ℂ) : w ∈ logDomain R ↔ Real.exp w.re < R := Iff.rfl

/-- The defining lifted equation and analyticity condition. -/
theorem isLiftedSolution_iff (p q : ℂ → ℂ) (R : ℝ) (y : ℂ → ℂ) :
    IsLiftedSolution p q R y ↔ AnalyticOnNhd ℂ y (logDomain R) ∧
      ∀ w ∈ logDomain R, iteratedDeriv 2 y w +
        (exp w * p (exp w) - 1) * deriv y w + exp (2 * w) * q (exp w) * y w = 0 := Iff.rfl

/-- The defining solution-jet matrix. -/
theorem fundamentalMatrix_def (F : Fin 2 → ℂ → ℂ) (w : ℂ) :
    fundamentalMatrix F w = !![F 0 w, F 1 w; deriv (F 0) w, deriv (F 1) w] := rfl

/-- The defining positive-circuit change matrix. -/
theorem circuitMatrix_def (F : Fin 2 → ℂ → ℂ) (w₀ : ℂ) : circuitMatrix F w₀ =
    (fundamentalMatrix F w₀)⁻¹ * fundamentalMatrix F (w₀ + 2 * Real.pi * I) := rfl

/-- The logarithmic cover is open. -/
theorem isOpen_logDomain (R : ℝ) : IsOpen (logDomain R) :=
  isOpen_lt (Real.continuous_exp.comp continuous_re) continuous_const
/-- A positive logarithmic cover is a convex half-plane. -/
theorem convex_logDomain {R : ℝ} (hR : 0 < R) : Convex ℝ (logDomain R) := by
  have heq : logDomain R = Complex.reLm ⁻¹' Iio (Real.log R) := by
    ext w
    exact (Real.lt_log_iff_exp_lt hR).symm
  rw [heq]
  exact (convex_Iio (Real.log R)).linear_preimage Complex.reLm
/-- Exponentiation maps the logarithmic domain into its punctured disc. -/
theorem exp_mem_ball_sdiff {R : ℝ} {w : ℂ} (hw : w ∈ logDomain R) :
    exp w ∈ Metric.ball (0 : ℂ) R \ {0} := by
  refine ⟨?_, exp_ne_zero _⟩
  simpa only [Metric.mem_ball, dist_zero_right, norm_exp] using
    (mem_logDomain_iff R w).mp hw
/-- Lifted coefficient functions are analytic on the logarithmic cover. -/
theorem analyticOnNhd_lifted_coefficients {R : ℝ} {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (Metric.ball 0 R \ {0}))
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R \ {0})) :
    AnalyticOnNhd ℂ (fun w => 1 - exp w * p (exp w)) (logDomain R) ∧
      AnalyticOnNhd ℂ (fun w => -exp (2 * w) * q (exp w)) (logDomain R) := by
  constructor
  · intro w hw
    exact analyticAt_const.sub (analyticAt_cexp.mul
      ((hp _ (exp_mem_ball_sdiff hw)).comp analyticAt_cexp))
  · intro w hw
    exact (((analyticAt_const.mul analyticAt_id).cexp).neg).mul
      ((hq _ (exp_mem_ball_sdiff hw)).comp analyticAt_cexp)
/-- A lifted analytic solution is determined by its value and first derivative. -/
theorem IsLiftedSolution.eqOn_of_jet {R : ℝ} (hR : 0 < R) {p q f g : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (Metric.ball 0 R \ {0}))
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R \ {0}))
    (hf : IsLiftedSolution p q R f) (hg : IsLiftedSolution p q R g)
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R)
    (h₀ : f w₀ = g w₀) (h₁ : deriv f w₀ = deriv g w₀) : EqOn f g (logDomain R) := by
  have hc := analyticOnNhd_lifted_coefficients hp hq
  apply ODE.eqOn_of_ode (isOpen_logDomain R) (convex_logDomain hR).isPreconnected
    hf.1 hg.1 hw₀ (hc.1 w₀ hw₀).contDiffAt (hc.2 w₀ hw₀).contDiffAt
    (fun w hw => ?_) (fun w hw => ?_) h₀ h₁
  · have he := hf.2 w hw
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at he
    linear_combination he
  · have he := hg.2 w hw
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at he
    linear_combination he
/-- A constant linear combination remains a lifted solution. -/
theorem IsLiftedSolution.linearCombination {R : ℝ} {p q f g : ℂ → ℂ}
    (hf : IsLiftedSolution p q R f) (hg : IsLiftedSolution p q R g) (a b : ℂ) :
    IsLiftedSolution p q R (fun w => f w * a + g w * b) := by
  have han : AnalyticOnNhd ℂ (fun w => f w * a + g w * b) (logDomain R) := fun w hw =>
    ((hf.1 w hw).mul analyticAt_const).add ((hg.1 w hw).mul analyticAt_const)
  have hd (w : ℂ) (hw : w ∈ logDomain R) :
      deriv (fun z => f z * a + g z * b) w = deriv f w * a + deriv g w * b :=
    (((hf.1 w hw).differentiableAt.hasDerivAt.mul_const a).add
      ((hg.1 w hw).differentiableAt.hasDerivAt.mul_const b)).deriv
  refine ⟨han, fun w hw => ?_⟩
  have he : deriv (fun z => f z * a + g z * b) =ᶠ[𝓝 w]
      fun z => deriv f z * a + deriv g z * b :=
    eventually_of_mem ((isOpen_logDomain R).mem_nhds hw) hd
  have hdd := ((((hf.1 w hw).deriv.differentiableAt.hasDerivAt.mul_const a).add
    ((hg.1 w hw).deriv.differentiableAt.hasDerivAt.mul_const b))).deriv
  simp only [Pi.add_def] at hdd
  have hfe := hf.2 w hw
  have hge := hg.2 w hw
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hfe hge ⊢
  rw [he.deriv_eq, hdd, hd w hw]
  linear_combination a * hfe + b * hge

/-- The jet of a constant linear combination is the corresponding matrix product. -/
theorem fundamentalMatrix_linearCombination {R : ℝ} {p q : ℂ → ℂ}
    {F : Fin 2 → ℂ → ℂ} (hF : ∀ j, IsLiftedSolution p q R (F j))
    (A : Matrix (Fin 2) (Fin 2) ℂ) {w : ℂ} (hw : w ∈ logDomain R) :
    fundamentalMatrix (fun j z => F 0 z * A 0 j + F 1 z * A 1 j) w =
      fundamentalMatrix F w * A := by
  have hd (j : Fin 2) : deriv (fun z => F 0 z * A 0 j + F 1 z * A 1 j) w =
      deriv (F 0) w * A 0 j + deriv (F 1) w * A 1 j := by
    simpa only [Pi.add_def] using
      ((((hF 0).1 w hw).differentiableAt.hasDerivAt.mul_const (A 0 j)).add
        (((hF 1).1 w hw).differentiableAt.hasDerivAt.mul_const (A 1 j))).deriv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fundamentalMatrix, Matrix.mul_apply,
    Fin.sum_univ_two, hd]

/-- The first row consists of solution values. -/
@[simp] theorem fundamentalMatrix_zero (F : Fin 2 → ℂ → ℂ) (w : ℂ) (j : Fin 2) :
    fundamentalMatrix F w 0 j = F j w := by
  fin_cases j <;> rfl

/-- The second row consists of first derivatives. -/
@[simp] theorem fundamentalMatrix_one (F : Fin 2 → ℂ → ℂ) (w : ℂ) (j : Fin 2) :
    fundamentalMatrix F w 1 j = deriv (F j) w := by
  fin_cases j <;> rfl

/-- A constant change of jets at one point holds on the entire logarithmic domain. -/
theorem fundamentalMatrix_eq_mul_of_eq_at {R : ℝ} (hR : 0 < R) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (Metric.ball 0 R \ {0}))
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R \ {0}))
    {F G : Fin 2 → ℂ → ℂ} (hF : ∀ j, IsLiftedSolution p q R (F j))
    (hG : ∀ j, IsLiftedSolution p q R (G j))
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hjet : fundamentalMatrix G w₀ = fundamentalMatrix F w₀ * A) :
    ∀ w ∈ logDomain R, fundamentalMatrix G w = fundamentalMatrix F w * A := by
  let H := fun j z => F 0 z * A 0 j + F 1 z * A 1 j
  have hH (j : Fin 2) : IsLiftedSolution p q R (H j) :=
    (hF 0).linearCombination (hF 1) (A 0 j) (A 1 j)
  have hlocal : fundamentalMatrix G w₀ = fundamentalMatrix H w₀ := by
    rw [fundamentalMatrix_linearCombination hF A hw₀]
    exact hjet
  have heq (j : Fin 2) : EqOn (G j) (H j) (logDomain R) := by
    apply (hG j).eqOn_of_jet hR hp hq (hH j) hw₀
    · simpa only [fundamentalMatrix_zero] using congrArg (fun M => M 0 j) hlocal
    · simpa only [fundamentalMatrix_one] using congrArg (fun M => M 1 j) hlocal
  intro w hw
  rw [← fundamentalMatrix_linearCombination hF A hw]
  ext i j
  have he : G j =ᶠ[𝓝 w] H j :=
    eventually_of_mem ((isOpen_logDomain R).mem_nhds hw) (heq j)
  have hz := heq j hw
  have hd := he.deriv_eq
  fin_cases i <;> fin_cases j <;> first
    | simpa [fundamentalMatrix, H] using hz
    | simpa [fundamentalMatrix, H] using hd

/-- Deck transformations preserve the logarithmic domain. -/
theorem mem_logDomain_add_period {R : ℝ} {w : ℂ} (m : ℤ) :
    w + 2 * Real.pi * I * m ∈ logDomain R ↔ w ∈ logDomain R := by
  simp [logDomain, mul_re, mul_im]

/-- The lifted equation is invariant under deck transformations. -/
theorem IsLiftedSolution.shift {R : ℝ} {p q f : ℂ → ℂ}
    (hf : IsLiftedSolution p q R f) (m : ℤ) :
    IsLiftedSolution p q R (fun w => f (w + 2 * Real.pi * I * m)) := by
  have hd (w : ℂ) : deriv (fun z => f (z + 2 * Real.pi * I * m)) w =
      deriv f (w + 2 * Real.pi * I * m) := deriv_comp_add_const _ _ _
  refine ⟨?_, fun w hw => ?_⟩
  · intro w hw
    exact (hf.1 _ ((mem_logDomain_add_period m).mpr hw)).comp
      (f := fun z : ℂ => z + 2 * Real.pi * I * m)
      (analyticAt_id.add analyticAt_const)
  have he := hf.2 _ ((mem_logDomain_add_period m).mpr hw)
  have hp (m : ℤ) (z : ℂ) : exp (z + 2 * Real.pi * I * m) = exp z := by
    simpa only [mul_comm (2 * Real.pi * I) (m : ℂ)] using
      (exp_periodic.int_mul m) z
  have htwo : exp (2 * (w + 2 * Real.pi * I * m)) = exp (2 * w) := by
    have ha : 2 * (w + 2 * Real.pi * I * m) =
        2 * w + 2 * Real.pi * I * ((2 * m : ℤ) : ℂ) := by push_cast; ring
    rw [ha, hp]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at he ⊢
  rw [funext hd, deriv_comp_add_const]
  simpa only [hp m, htwo] using he

/-- Translation carries the two rows of the fundamental matrix together. -/
theorem fundamentalMatrix_shift (F : Fin 2 → ℂ → ℂ) (w : ℂ) (m : ℤ) :
    fundamentalMatrix (fun j z => F j (z + 2 * Real.pi * I * m)) w =
      fundamentalMatrix F (w + 2 * Real.pi * I * m) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fundamentalMatrix, deriv_comp_add_const]

/-- The change of jets after any integer number of circuits is constant. -/
theorem fundamentalMatrix_add_int_period {R : ℝ} (hR : 0 < R) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (Metric.ball 0 R \ {0}))
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R \ {0}))
    {F : Fin 2 → ℂ → ℂ} (hF : ∀ j, IsLiftedSolution p q R (F j))
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R) (hdet : (fundamentalMatrix F w₀).det ≠ 0)
    (m : ℤ) : ∀ w ∈ logDomain R, fundamentalMatrix F (w + 2 * Real.pi * I * m) =
      fundamentalMatrix F w * ((fundamentalMatrix F w₀)⁻¹ *
        fundamentalMatrix F (w₀ + 2 * Real.pi * I * m)) := by
  intro w hw
  have hjet : fundamentalMatrix (fun j z => F j (z + 2 * Real.pi * I * m)) w₀ =
      fundamentalMatrix F w₀ * ((fundamentalMatrix F w₀)⁻¹ *
        fundamentalMatrix F (w₀ + 2 * Real.pi * I * m)) := by
    rw [fundamentalMatrix_shift, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  simpa only [fundamentalMatrix_shift] using
    fundamentalMatrix_eq_mul_of_eq_at hR hp hq hF (fun j => (hF j).shift m) hw₀
      ((fundamentalMatrix F w₀)⁻¹ * fundamentalMatrix F (w₀ + 2 * Real.pi * I * m))
      hjet w hw

/-- The one-period change matrix acts at every point of the logarithmic cover. -/
theorem fundamentalMatrix_add_period {R : ℝ} (hR : 0 < R) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (Metric.ball 0 R \ {0}))
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R \ {0}))
    {F : Fin 2 → ℂ → ℂ} (hF : ∀ j, IsLiftedSolution p q R (F j))
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R) (hdet : (fundamentalMatrix F w₀).det ≠ 0) :
    ∀ w ∈ logDomain R, fundamentalMatrix F (w + 2 * Real.pi * I) =
      fundamentalMatrix F w * circuitMatrix F w₀ := by
  simpa only [Int.cast_one, mul_one, circuitMatrix] using
    fundamentalMatrix_add_int_period hR hp hq hF hw₀ hdet 1

/-- A lifted solution satisfies a holomorphic equation in normal form. -/
theorem IsLiftedSolution.deriv_deriv {R : ℝ} {p q f : ℂ → ℂ}
    (hf : IsLiftedSolution p q R f) {w : ℂ} (hw : w ∈ logDomain R) :
    deriv (deriv f) w = (1 - exp w * p (exp w)) * deriv f w +
      (-exp (2 * w) * q (exp w)) * f w := by
  have he := hf.2 w hw
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at he
  linear_combination he

/-- Every lifted solution is a constant linear combination of a fundamental pair. -/
theorem IsLiftedSolution.exists_linearCombination {R : ℝ} (hR : 0 < R)
    {p q : ℂ → ℂ} (hp : AnalyticOnNhd ℂ p (Metric.ball 0 R \ {0}))
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R \ {0}))
    {F : Fin 2 → ℂ → ℂ} (hF : ∀ j, IsLiftedSolution p q R (F j))
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R) (hdet : (fundamentalMatrix F w₀).det ≠ 0)
    {y : ℂ → ℂ} (hy : IsLiftedSolution p q R y) :
    ∃ a b : ℂ, ∀ w ∈ logDomain R, y w = a * F 0 w + b * F 1 w := by
  have hc := analyticOnNhd_lifted_coefficients hp hq
  have hW : ODE.wronskian (F 0) (F 1) w₀ ≠ 0 := by
    simpa [fundamentalMatrix, Matrix.det_fin_two, ODE.wronskian] using hdet
  obtain ⟨c, he, _⟩ := ODE.existsUnique_linearCombination_of_analytic_of_wronskian_ne_zero
    (isOpen_logDomain R) (convex_logDomain hR).isPreconnected
    (hF 0).1 (hF 1).1 hy.1 hw₀ (hc.1 w₀ hw₀).contDiffAt (hc.2 w₀ hw₀).contDiffAt
    (fun w hw => (hF 0).deriv_deriv hw) (fun w hw => (hF 1).deriv_deriv hw)
    (fun w hw => hy.deriv_deriv hw) hW
  exact ⟨c.1, c.2, he⟩

/-- Any two points of the logarithmic half-plane lie in a disc contained in it. -/
theorem exists_ball_subset_logDomain {R : ℝ} (hR : 0 < R) {w₀ w : ℂ}
    (hw₀ : w₀ ∈ logDomain R) (hw : w ∈ logDomain R) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ w₀ ∈ ball c r ∧ w ∈ ball c r ∧
      ball c r ⊆ logDomain R := by
  let a := Real.log R
  have h₀ : w₀.re < a := (Real.lt_log_iff_exp_lt hR).mpr hw₀
  have h : w.re < a := (Real.lt_log_iff_exp_lt hR).mpr hw
  let δ := min (a - w₀.re) (a - w.re)
  have hδ : 0 < δ := lt_min (sub_pos.mpr h₀) (sub_pos.mpr h)
  let N := ‖w₀ - (a : ℂ)‖ ^ 2 + ‖w - (a : ℂ)‖ ^ 2
  have hN : 0 ≤ N := add_nonneg (sq_nonneg _) (sq_nonneg _)
  let t := (N + 1) / (2 * δ)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have hmul : 2 * δ * t = N + 1 := by
    dsimp only [t]
    field_simp
  have hmem (z : ℂ) (hz : δ ≤ a - z.re) (hn : ‖z - (a : ℂ)‖ ^ 2 ≤ N) :
      z ∈ ball ((a - t : ℝ) : ℂ) t := by
    have he : ‖z - ((a - t : ℝ) : ℂ)‖ ^ 2 =
        ‖z - (a : ℂ)‖ ^ 2 + 2 * t * (z.re - a) + t ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im,
        ofReal_re, ofReal_im, sub_zero]
      ring
    rw [mem_ball, dist_eq_norm]
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hz), norm_nonneg (z - ((a - t : ℝ) : ℂ))]
  refine ⟨((a - t : ℝ) : ℂ), t, ht, hmem w₀ (min_le_left _ _) ?_,
    hmem w (min_le_right _ _) ?_, ?_⟩
  · dsimp only [N]
    linarith [sq_nonneg ‖w - (a : ℂ)‖]
  · dsimp only [N]
    linarith [sq_nonneg ‖w₀ - (a : ℂ)‖]
  · intro z hz
    have hre : z.re - (a - t) ≤ ‖z - ((a - t : ℝ) : ℂ)‖ := by
      simpa only [sub_re, ofReal_re] using re_le_norm (z - ((a - t : ℝ) : ℂ))
    have hz' : ‖z - ((a - t : ℝ) : ℂ)‖ < t := mem_ball_iff_norm.mp hz
    apply (Real.lt_log_iff_exp_lt hR).mp
    linarith

/-- Every ordinary solution germ on a punctured disc has a normalized
fundamental continuation to its logarithmic cover. Olver, Chapter 13, §2. -/
theorem exists_normalized_lifted_basis {R : ℝ} (hR : 0 < R) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (Metric.ball 0 R \ {0}))
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R \ {0}))
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R) :
    ∃ F : Fin 2 → ℂ → ℂ, (∀ j, IsLiftedSolution p q R (F j)) ∧
      fundamentalMatrix F w₀ = 1 ∧
      ∀ w ∈ logDomain R, (fundamentalMatrix F w).det ≠ 0 := by
  have hc := analyticOnNhd_lifted_coefficients hp hq
  have hballs : ∀ w ∈ logDomain R, ∃ c : ℂ, ∃ r : ℝ,
      w₀ ∈ ball c r ∧ w ∈ ball c r ∧ ball c r ⊆ logDomain R := by
    intro w hw
    obtain ⟨c, r, _, h₀, h, hs⟩ := exists_ball_subset_logDomain hR hw₀ hw
    exact ⟨c, r, h₀, h, hs⟩
  obtain ⟨f, hf, hfe, hf₀, hf₁⟩ :=
    ODE.exists_analytic_solution_linear_ode_of_ball_cover hc.1 hc.2 hw₀ hballs 1 0
  obtain ⟨g, hg, hge, hg₀, hg₁⟩ :=
    ODE.exists_analytic_solution_linear_ode_of_ball_cover hc.1 hc.2 hw₀ hballs 0 1
  have hsol (y : ℂ → ℂ) (hy : AnalyticOnNhd ℂ y (logDomain R))
      (he : ∀ w ∈ logDomain R, deriv (deriv y) w =
        (1 - exp w * p (exp w)) * deriv y w + (-exp (2 * w) * q (exp w)) * y w) :
      IsLiftedSolution p q R y := by
    refine ⟨hy, fun w hw => ?_⟩
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [he w hw]
    ring
  refine ⟨![f, g], ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hsol f hf hfe
    · exact hsol g hg hge
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [fundamentalMatrix, hf₀, hf₁, hg₀, hg₁]
  · intro w hw
    have hW : ODE.wronskian f g w ≠ 0 :=
      ODE.wronskian_ne_zero_of_analytic (isOpen_logDomain R)
        (convex_logDomain hR).isPreconnected hc.1 hc.2 hf hg hfe hge hw₀
        (by simp [ODE.wronskian, hf₀, hf₁, hg₀, hg₁]) hw
    simpa [fundamentalMatrix, Matrix.det_fin_two, ODE.wronskian] using hW

/-- The actual circuit matrix is invertible and represents every integer
continuation. The domain Multiplicative Z records addition of circuit numbers.
Olver, Chapter 13, §2, pp. 480–482. -/
theorem exists_circuit_representation {R : ℝ} (hR : 0 < R) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (Metric.ball 0 R \ {0}))
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R \ {0}))
    {F : Fin 2 → ℂ → ℂ} (hF : ∀ j, IsLiftedSolution p q R (F j))
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R) (hdet : (fundamentalMatrix F w₀).det ≠ 0) :
    ∃ ρ : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) ℂ,
      (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) = circuitMatrix F w₀ ∧
      ∀ m : ℤ, ∀ w ∈ logDomain R,
        fundamentalMatrix F (w + 2 * Real.pi * I * m) =
          fundamentalMatrix F w * (ρ (Multiplicative.ofAdd m) : Matrix (Fin 2) (Fin 2) ℂ) := by
  let C : ℤ → Matrix (Fin 2) (Fin 2) ℂ := fun m => (fundamentalMatrix F w₀)⁻¹ *
    fundamentalMatrix F (w₀ + 2 * Real.pi * I * m)
  have hact (m : ℤ) := fundamentalMatrix_add_int_period hR hp hq hF hw₀ hdet m
  have hzero : C 0 = 1 := by
    simp only [C, Int.cast_zero, mul_zero, add_zero,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
  have hadd (a b : ℤ) : C (a + b) = C a * C b := by
    have hw := (mem_logDomain_add_period a).mpr hw₀
    have he : w₀ + 2 * Real.pi * I * ((a + b : ℤ) : ℂ) =
        (w₀ + 2 * Real.pi * I * a) + 2 * Real.pi * I * b := by push_cast; ring
    dsimp only [C]
    rw [he, hact b _ hw, hact a _ hw₀]
    simp only [Matrix.mul_assoc]
  have hC (m : ℤ) : (C m).det ≠ 0 := by
    have he := congrArg Matrix.det (hadd (-m) m)
    rw [neg_add_cancel, hzero, Matrix.det_one, Matrix.det_mul] at he
    intro hz
    simp only [hz, mul_zero] at he
    exact one_ne_zero he
  let ρ : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) ℂ :=
    { toFun := fun m => Matrix.nonsingInvUnit (C m.toAdd) (isUnit_iff_ne_zero.mpr (hC _))
      map_one' := by apply Units.ext; exact hzero
      map_mul' := fun a b => by apply Units.ext; exact hadd a.toAdd b.toAdd }
  refine ⟨ρ, ?_, ?_⟩
  · simp [ρ, C, Matrix.nonsingInvUnit, circuitMatrix]
  · exact hact

/-- Changing the actual solution basis conjugates its circuit matrix.
Olver, Chapter 13, §2, pp. 480–482. -/
theorem circuitMatrix_change_basis {F G : Fin 2 → ℂ → ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ w, fundamentalMatrix G w = fundamentalMatrix F w * A) (w₀ : ℂ) :
    circuitMatrix G w₀ = A⁻¹ * circuitMatrix F w₀ * A := by
  simp only [circuitMatrix, hG, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- Cayley–Hamilton applied to actual continuation gives the second-circuit
identity for every solution, not merely for the two basis vectors.
Olver, Chapter 13, §2, pp. 480–482. -/
theorem liftedSolution_second_circuit {R : ℝ} (hR : 0 < R) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (Metric.ball 0 R \ {0}))
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R \ {0}))
    {F : Fin 2 → ℂ → ℂ} (hF : ∀ j, IsLiftedSolution p q R (F j))
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R) (hdet : (fundamentalMatrix F w₀).det ≠ 0)
    {y : ℂ → ℂ} (hy : IsLiftedSolution p q R y) {w : ℂ} (hw : w ∈ logDomain R) :
    y (w + 4 * Real.pi * I) - (circuitMatrix F w₀).trace * y (w + 2 * Real.pi * I) +
      (circuitMatrix F w₀).det * y w = 0 := by
  obtain ⟨a, b, hycomb⟩ := hy.exists_linearCombination hR hp hq hF hw₀ hdet
  have hw₁ : w + 2 * Real.pi * I ∈ logDomain R := by
    simpa only [Int.cast_one, mul_one] using (mem_logDomain_add_period 1).mpr hw
  have hw₂ : w + 4 * Real.pi * I ∈ logDomain R := by
    convert (mem_logDomain_add_period 2).mpr hw using 1
    norm_num
    ring
  let M := circuitMatrix F w₀
  have he₁ := fundamentalMatrix_add_period hR hp hq hF hw₀ hdet w hw
  have he₂ := fundamentalMatrix_add_period hR hp hq hF hw₀ hdet _ hw₁
  have htwice : (w + 2 * Real.pi * I) + 2 * Real.pi * I = w + 4 * Real.pi * I := by ring
  rw [htwice, he₁] at he₂
  have hcol (j : Fin 2) : F j (w + 4 * Real.pi * I) - M.trace *
      F j (w + 2 * Real.pi * I) + M.det * F j w = 0 := by
    have hchar : M * M - M.trace • M +
        M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      simpa [Matrix.charpoly_fin_two, pow_two, Algebra.algebraMap_eq_smul_one] using
        Matrix.aeval_self_charpoly M
    have ha := congrArg (fun N => (fundamentalMatrix F w * N) 0 j) hchar
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_zero, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at ha
    rw [← Matrix.mul_assoc] at ha
    rw [← he₂, ← he₁] at ha
    simpa only [fundamentalMatrix_zero] using ha
  rw [hycomb _ hw₂, hycomb _ hw₁, hycomb _ hw]
  linear_combination a * hcol 0 + b * hcol 1

/-- A regularized Frobenius equation gives a solution on the logarithmic cover. -/
theorem isLiftedSolution_exp_mul_comp {R : ℝ} {P Q Y : ℂ → ℂ} {α : ℂ}
    (hY : AnalyticOnNhd ℂ Y (Metric.ball 0 R))
    (hE : ∀ z ∈ Metric.ball 0 R, z ^ 2 * deriv (deriv Y) z +
      z * (2 * α + P z) * deriv Y z + (α * (α - 1) + α * P z + Q z) * Y z = 0) :
    IsLiftedSolution (fun z => P z / z) (fun z => Q z / z ^ 2) R
      (fun w => exp (α * w) * Y (exp w)) := by
  have hmem {w : ℂ} (hw : w ∈ logDomain R) : exp w ∈ Metric.ball 0 R :=
    (exp_mem_ball_sdiff hw).1
  refine ⟨fun w hw => (analyticAt_const.mul analyticAt_id).cexp.mul
    ((hY _ (hmem hw)).comp analyticAt_cexp), fun w hw => ?_⟩
  have he := Complex.exp_mul_comp_residual (α := α) (P := P (exp w)) (Q := Q (exp w))
    (hY _ (hmem hw))
  dsimp only at he
  rw [hE _ (hmem hw), mul_zero] at he
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hexp : exp (2 * w) = exp w ^ 2 := by rw [two_mul, exp_add, pow_two]
  rw [hexp]
  have hpcoef : exp w * (P (exp w) / exp w) = P (exp w) := by field_simp
  have hqcoef : exp w ^ 2 * (Q (exp w) / exp w ^ 2) = Q (exp w) := by field_simp
  rw [hpcoef, hqcoef]
  exact he

/-- Exponential Frobenius factors have their indicial exponentials as circuit multipliers. -/
theorem fundamentalMatrix_exp_mul_comp_add_period (Y Z : ℂ → ℂ) (α β w : ℂ) :
    fundamentalMatrix ![fun v => exp (α * v) * Y (exp v),
      fun v => exp (β * v) * Z (exp v)] (w + 2 * Real.pi * I) =
    fundamentalMatrix ![fun v => exp (α * v) * Y (exp v),
      fun v => exp (β * v) * Z (exp v)] w *
        Matrix.diagonal ![exp (2 * Real.pi * I * α), exp (2 * Real.pi * I * β)] := by
  have hper (γ : ℂ) (T : ℂ → ℂ) (v : ℂ) :
      exp (γ * (v + 2 * Real.pi * I)) * T (exp (v + 2 * Real.pi * I)) =
        (exp (γ * v) * T (exp v)) * exp (2 * Real.pi * I * γ) := by
    rw [mul_add, exp_add, exp_periodic]
    rw [mul_comm γ (2 * Real.pi * I)]
    ring
  have hd (γ : ℂ) (T : ℂ → ℂ) :
      deriv (fun v => exp (γ * v) * T (exp v)) (w + 2 * Real.pi * I) =
        deriv (fun v => exp (γ * v) * T (exp v)) w * exp (2 * Real.pi * I * γ) := by
    have he := congrArg (fun f : ℂ → ℂ => deriv f w) (funext (hper γ T))
    rw [deriv_comp_add_const (fun v => exp (γ * v) * T (exp v))
      (2 * Real.pi * I) w, deriv_mul_const_field] at he
    exact he
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fundamentalMatrix, Matrix.mul_diagonal, hper, hd]

/-- Distinct normalized Frobenius exponents give a nonsingular jet at some lifted point. -/
theorem exists_det_exp_mul_comp_ne_zero {R : ℝ} (hR : 0 < R) {Y Z : ℂ → ℂ} {α β : ℂ}
    (hY : AnalyticOnNhd ℂ Y (Metric.ball 0 R))
    (hZ : AnalyticOnNhd ℂ Z (Metric.ball 0 R)) (hY₀ : Y 0 = 1) (hZ₀ : Z 0 = 1)
    (hab : α ≠ β) : ∃ w ∈ logDomain R,
      (fundamentalMatrix ![fun v => exp (α * v) * Y (exp v),
        fun v => exp (β * v) * Z (exp v)] w).det ≠ 0 := by
  let W := fun z : ℂ => z * (Y z * deriv Z z - Z z * deriv Y z) +
    (β - α) * Y z * Z z
  have haY := hY 0 (Metric.mem_ball_self hR)
  have haZ := hZ 0 (Metric.mem_ball_self hR)
  have hcont : ContinuousAt W 0 :=
    (continuousAt_id.mul ((haY.continuousAt.mul haZ.deriv.continuousAt).sub
      (haZ.continuousAt.mul haY.deriv.continuousAt))).add
        ((continuousAt_const.mul haY.continuousAt).mul haZ.continuousAt)
  have hW₀ : W 0 ≠ 0 := by
    simpa only [W, zero_mul, zero_add, hY₀, hZ₀, mul_one] using sub_ne_zero.mpr hab.symm
  obtain ⟨ε, hε, heps⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hW₀)
  let t := min R ε / 2
  have hmin : 0 < min R ε := lt_min hR hε
  have ht : 0 < t := by dsimp only [t]; linarith
  have htm : t < min R ε := by dsimp only [t]; linarith
  have htR := htm.trans_le (min_le_left R ε)
  have htε := htm.trans_le (min_le_right R ε)
  have htne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have htbound : ‖(t : ℂ)‖ < R := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos ht] using htR
  have hWt : W (t : ℂ) ≠ 0 := heps (by
    simpa only [dist_zero_right, norm_real, Real.norm_eq_abs, abs_of_pos ht] using htε)
  let w := log (t : ℂ)
  have hwe : exp w = t := exp_log htne
  have hw : w ∈ logDomain R := by
    rw [mem_logDomain_iff, ← norm_exp, hwe]
    exact htbound
  refine ⟨w, hw, ?_⟩
  have hYw := hY (exp w) ((exp_mem_ball_sdiff hw).1)
  have hZw := hZ (exp w) ((exp_mem_ball_sdiff hw).1)
  have hformula := Complex.wronskian_exp_mul_comp (α := α) (β := β) hYw hZw
  have hWlift : ODE.wronskian (fun v => exp (α * v) * Y (exp v))
      (fun v => exp (β * v) * Z (exp v)) w ≠ 0 := by
    rw [hformula, hwe]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) hWt
  simpa [fundamentalMatrix, Matrix.det_fin_two, ODE.wronskian] using hWlift
/-- A local lifted fundamental basis with a prescribed circuit matrix conjugates any basis. -/
theorem exists_conjugatingMatrix_of_local_basis {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrR : r ≤ R) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (Metric.ball 0 R \ {0}))
    (hq : AnalyticOnNhd ℂ q (Metric.ball 0 R \ {0}))
    {F G : Fin 2 → ℂ → ℂ} (hF : ∀ j, IsLiftedSolution p q R (F j))
    (hG : ∀ j, IsLiftedSolution p q r (G j)) {w₀ v : ℂ}
    (hw₀ : w₀ ∈ logDomain R) (hdet : (fundamentalMatrix F w₀).det ≠ 0)
    (hv : v ∈ logDomain r) (hdetG : (fundamentalMatrix G v).det ≠ 0)
    (C : Matrix (Fin 2) (Fin 2) ℂ)
    (hC : ∀ w ∈ logDomain r, fundamentalMatrix G (w + 2 * Real.pi * I) =
      fundamentalMatrix G w * C) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, B.det ≠ 0 ∧
      circuitMatrix F w₀ = B * C * B⁻¹ := by
  have hdom : logDomain r ⊆ logDomain R := fun _ hw => lt_of_lt_of_le hw hrR
  have hpqr : Metric.ball (0 : ℂ) r \ {0} ⊆ Metric.ball 0 R \ {0} :=
    fun _ hz => ⟨Metric.ball_subset_ball hrR hz.1, hz.2⟩
  have hFr (j : Fin 2) : IsLiftedSolution p q r (F j) :=
    ⟨(hF j).1.mono hdom, fun w hw => (hF j).2 w (hdom hw)⟩
  have hc := analyticOnNhd_lifted_coefficients hp hq
  have hdetv : (fundamentalMatrix F v).det ≠ 0 := by
    have he := ODE.wronskian_ne_zero_of_analytic (isOpen_logDomain R)
      (convex_logDomain hR).isPreconnected hc.1 hc.2 (hF 0).1 (hF 1).1
      (fun w hw => (hF 0).deriv_deriv hw) (fun w hw => (hF 1).deriv_deriv hw) hw₀
      (by simpa [fundamentalMatrix, Matrix.det_fin_two, ODE.wronskian] using hdet) (hdom hv)
    simpa [fundamentalMatrix, Matrix.det_fin_two, ODE.wronskian] using he
  let B := (fundamentalMatrix F v)⁻¹ * fundamentalMatrix G v
  have hB : B.det ≠ 0 := by
    simp only [B, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (inv_ne_zero hdetv) hdetG
  have hjet : fundamentalMatrix G v = fundamentalMatrix F v * B := by
    dsimp only [B]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetv),
      Matrix.one_mul]
  have hcomp := fundamentalMatrix_eq_mul_of_eq_at hr (hp.mono hpqr) (hq.mono hpqr)
    hFr hG hv B hjet
  have hvshift : v + 2 * Real.pi * I ∈ logDomain r := by
    simpa only [Int.cast_one, mul_one] using (mem_logDomain_add_period 1).mpr hv
  have hFshift := fundamentalMatrix_add_period hR hp hq hF hw₀ hdet v (hdom hv)
  have he : fundamentalMatrix F v * circuitMatrix F w₀ * B =
      fundamentalMatrix F v * B * C := by
    rw [← hFshift, ← hcomp _ hvshift, ← hjet]
    exact hC v hv
  have he' := congrArg (fun A => (fundamentalMatrix F v)⁻¹ * A) he
  simp only [← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetv), Matrix.one_mul] at he'
  refine ⟨B, hB, ?_⟩
  calc
    circuitMatrix F w₀ = (circuitMatrix F w₀ * B) * B⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
        Matrix.mul_one]
    _ = B * C * B⁻¹ := by rw [he']

/-- Regular-singular nonresonant circuit eigenvalues are the exponentials of
the indicial roots. Olver, Chapter 13, §2, pp. 480–482. -/
theorem exists_regularSingular_diagonalization {R : ℝ} (hR : 0 < R) {P Q : ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P (Metric.ball 0 R))
    (hQ : AnalyticOnNhd ℂ Q (Metric.ball 0 R))
    {α β : ℂ} (hα : α * (α - 1) + P 0 * α + Q 0 = 0)
    (hβ : β * (β - 1) + P 0 * β + Q 0 = 0)
    (hres : ∀ m : ℤ, α - β ≠ (m : ℂ))
    {F : Fin 2 → ℂ → ℂ}
    (hF : ∀ j, IsLiftedSolution (fun z => P z / z) (fun z => Q z / z ^ 2) R (F j))
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R) (hdet : (fundamentalMatrix F w₀).det ≠ 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, B.det ≠ 0 ∧ circuitMatrix F w₀ =
      B * diagonal ![exp (2 * Real.pi * I * α), exp (2 * Real.pi * I * β)] * B⁻¹ := by
  have hab : α - β ≠ 0 := by simpa only [Int.cast_zero] using hres 0
  have hprod0 : (α - β) * (α + β + P 0 - 1) = 0 := by
    linear_combination hα - hβ
  have hsum0 := (mul_eq_zero.mp hprod0).resolve_left hab
  have hsum : α + β = 1 - P 0 := by linear_combination hsum0
  have hprod : α * β = Q 0 := by linear_combination α * hsum0 - hα
  have hdenα : ∀ n : ℕ, 1 ≤ n →
      (α + n) * (α + n - 1) + P 0 * (α + n) + Q 0 ≠ 0 := by
    intro n hn he
    rw [Complex.frobenius_indicial_shift hsum hprod] at he
    have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hz := (mul_eq_zero.mp he).resolve_left hn₀
    apply hres (-(n : ℤ))
    push_cast
    linear_combination hz
  have hdenβ : ∀ n : ℕ, 1 ≤ n →
      (β + n) * (β + n - 1) + P 0 * (β + n) + Q 0 ≠ 0 := by
    intro n hn he
    rw [Complex.frobenius_indicial_shift (α₁ := β) (α₂ := α)
      (by simpa only [add_comm] using hsum)
      (by simpa only [mul_comm] using hprod)] at he
    have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hz := (mul_eq_zero.mp he).resolve_left hn₀
    apply hres (n : ℤ)
    push_cast
    linear_combination -hz
  have hP₀ := hP 0 (Metric.mem_ball_self hR)
  have hQ₀ := hQ 0 (Metric.mem_ball_self hR)
  obtain ⟨rα, hrα, Y, hY, hY₀, hEY⟩ :=
    ODE.exists_local_analytic_frobenius_factor hP₀ hQ₀ hα hdenα
  obtain ⟨rβ, hrβ, Z, hZ, hZ₀, hEZ⟩ :=
    ODE.exists_local_analytic_frobenius_factor hP₀ hQ₀ hβ hdenβ
  let r := min R (min rα rβ)
  have hr : 0 < r := lt_min hR (lt_min hrα hrβ)
  have hrR : r ≤ R := min_le_left _ _
  have hrrα : r ≤ rα := (min_le_right _ _).trans (min_le_left _ _)
  have hrrβ : r ≤ rβ := (min_le_right _ _).trans (min_le_right _ _)
  have hYr := hY.mono (Metric.ball_subset_ball hrrα)
  have hZr := hZ.mono (Metric.ball_subset_ball hrrβ)
  let G : Fin 2 → ℂ → ℂ := ![fun v => exp (α * v) * Y (exp v),
    fun v => exp (β * v) * Z (exp v)]
  have hG : ∀ j, IsLiftedSolution (fun z => P z / z) (fun z => Q z / z ^ 2) r (G j) := by
    intro j
    fin_cases j
    · exact isLiftedSolution_exp_mul_comp hYr (fun z hz => hEY z
        (lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_zero_right] using hz) hrrα))
    · exact isLiftedSolution_exp_mul_comp hZr (fun z hz => hEZ z
        (lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_zero_right] using hz) hrrβ))
  obtain ⟨v, hv, hdetG⟩ := exists_det_exp_mul_comp_ne_zero hr hYr hZr hY₀ hZ₀
    (sub_ne_zero.mp hab)
  have hp : AnalyticOnNhd ℂ (fun z => P z / z) (Metric.ball 0 R \ {0}) := by
    intro z hz
    exact (hP z hz.1).div analyticAt_id (by simpa only [mem_singleton_iff] using hz.2)
  have hq : AnalyticOnNhd ℂ (fun z => Q z / z ^ 2) (Metric.ball 0 R \ {0}) := by
    intro z hz
    exact (hQ z hz.1).div (analyticAt_id.pow 2)
      (pow_ne_zero _ (by simpa only [mem_singleton_iff] using hz.2))
  exact exists_conjugatingMatrix_of_local_basis hR hr hrR hp hq hF hG hw₀ hdet hv hdetG
    (Matrix.diagonal ![exp (2 * Real.pi * I * α), exp (2 * Real.pi * I * β)])
    (fun w _ => fundamentalMatrix_exp_mul_comp_add_period Y Z α β w)

/-- A regularized resonant pair lifts to a solution with a logarithmic contribution. -/
theorem isLiftedSolution_exp_mul_comp_log {R : ℝ} {P Q Y B : ℂ → ℂ} {α β c : ℂ} {N : ℕ}
    (hY : AnalyticOnNhd ℂ Y (Metric.ball 0 R))
    (hB : AnalyticOnNhd ℂ B (Metric.ball 0 R)) (hN : α - β = N)
    (hEY : ∀ z : ℂ, ‖z‖ < R → z ^ 2 * deriv (deriv Y) z +
      z * (2 * α + P z) * deriv Y z + (α * (α - 1) + α * P z + Q z) * Y z = 0)
    (hEB : ∀ z : ℂ, ‖z‖ < R → z ^ 2 * deriv (deriv B) z +
      z * (2 * β + P z) * deriv B z + (β * (β - 1) + β * P z + Q z) * B z =
        -c * z ^ N * (2 * z * deriv Y z + (2 * α + P z - 1) * Y z)) :
    IsLiftedSolution (fun z => P z / z) (fun z => Q z / z ^ 2) R
      (fun w => exp (β * w) * B (exp w) + c * (w * (exp (α * w) * Y (exp w)))) := by
  have hmem {w : ℂ} (hw : w ∈ logDomain R) : exp w ∈ Metric.ball 0 R :=
    (exp_mem_ball_sdiff hw).1
  have hnorm {w : ℂ} (hw : w ∈ logDomain R) : ‖exp w‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hmem hw
  have hA {w : ℂ} (hw : w ∈ logDomain R) :
      AnalyticAt ℂ (fun w => exp (α * w) * Y (exp w)) w :=
    (analyticAt_const.mul analyticAt_id).cexp.mul ((hY _ (hmem hw)).comp analyticAt_cexp)
  refine ⟨fun w hw => ((analyticAt_const.mul analyticAt_id).cexp.mul
    ((hB _ (hmem hw)).comp analyticAt_cexp)).add
      (analyticAt_const.mul (analyticAt_id.mul (hA hw))), fun w hw => ?_⟩
  have he := (Complex.exp_mul_comp_log_pair (α := α) (β := β) (c := c)
    (P := P (exp w)) (Q := Q (exp w)) (hY _ (hmem hw)) (hB _ (hmem hw))).1
  dsimp only at he
  have hexpN : exp (α * w) = exp (β * w) * exp w ^ N := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    linear_combination w * hN
  rw [hEY _ (hnorm hw), hEB _ (hnorm hw), hexpN] at he
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hexp : exp (2 * w) = exp w ^ 2 := by rw [two_mul, exp_add, pow_two]
  have hpcoef : exp w * (P (exp w) / exp w) = P (exp w) := by field_simp
  have hqcoef : exp w ^ 2 * (Q (exp w) / exp w ^ 2) = Q (exp w) := by field_simp
  rw [hexp, hpcoef, hqcoef, hexpN]
  linear_combination he

/-- The normalized logarithmic pair has a nonsingular lifted jet near the singular center. -/
theorem exists_det_exp_mul_comp_log_ne_zero {R : ℝ} (hR : 0 < R) {Y B : ℂ → ℂ}
    {α β c : ℂ} {N : ℕ} (hY : AnalyticOnNhd ℂ Y (Metric.ball 0 R))
    (hB : AnalyticOnNhd ℂ B (Metric.ball 0 R)) (hY₀ : Y 0 = 1)
    (hB₀ : B 0 = (if N = 0 then 0 else 1)) (hc : N = 0 → c = 1) (hN : α - β = N) :
    ∃ w ∈ logDomain R, (fundamentalMatrix ![fun v => exp (α * v) * Y (exp v),
      fun v => exp (β * v) * B (exp v) + c * (v * (exp (α * v) * Y (exp v)))] w).det ≠ 0 := by
  let W := fun z : ℂ => z * (Y z * deriv B z - B z * deriv Y z) +
    (β - α) * Y z * B z + c * z ^ N * Y z ^ 2
  have haY := hY 0 (Metric.mem_ball_self hR)
  have haB := hB 0 (Metric.mem_ball_self hR)
  have hcont : ContinuousAt W 0 :=
    ((continuousAt_id.mul ((haY.continuousAt.mul haB.deriv.continuousAt).sub
      (haB.continuousAt.mul haY.deriv.continuousAt))).add
        ((continuousAt_const.mul haY.continuousAt).mul haB.continuousAt)).add
          ((continuousAt_const.mul (continuousAt_id.pow N)).mul (haY.continuousAt.pow 2))
  have hW₀ : W 0 ≠ 0 := by
    by_cases hzero : N = 0
    · simp [W, hY₀, hB₀, hzero, hc hzero]
    · have hne : β - α ≠ 0 := by
        intro he
        have hn : (N : ℂ) = 0 := by linear_combination -hN - he
        exact hzero (Nat.cast_eq_zero.mp hn)
      simpa [W, hY₀, hB₀, hzero] using hne
  obtain ⟨ε, hε, heps⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hW₀)
  let t := min R ε / 2
  have hmin : 0 < min R ε := lt_min hR hε
  have ht : 0 < t := by dsimp only [t]; linarith
  have htm : t < min R ε := by dsimp only [t]; linarith
  have htR := htm.trans_le (min_le_left R ε)
  have htε := htm.trans_le (min_le_right R ε)
  have htne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have htbound : ‖(t : ℂ)‖ < R := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos ht] using htR
  have hWt : W (t : ℂ) ≠ 0 := heps (by
    simpa only [dist_zero_right, norm_real, Real.norm_eq_abs, abs_of_pos ht] using htε)
  let w := log (t : ℂ)
  have hwe : exp w = t := exp_log htne
  have hw : w ∈ logDomain R := by
    rw [mem_logDomain_iff, ← norm_exp, hwe]
    exact htbound
  refine ⟨w, hw, ?_⟩
  have hYw := hY (exp w) ((exp_mem_ball_sdiff hw).1)
  have hBw := hB (exp w) ((exp_mem_ball_sdiff hw).1)
  have hformula := (Complex.exp_mul_comp_log_pair (α := α) (β := β) (c := c)
    (P := 0) (Q := 0) hYw hBw).2
  dsimp only at hformula
  have hexpN : exp (α * w) = exp (β * w) * exp w ^ N := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    linear_combination w * hN
  have hWlift : ODE.wronskian (fun v => exp (α * v) * Y (exp v))
      (fun v => exp (β * v) * B (exp v) + c * (v * (exp (α * v) * Y (exp v)))) w ≠ 0 := by
    have he : ODE.wronskian (fun v => exp (α * v) * Y (exp v))
        (fun v => exp (β * v) * B (exp v) + c * (v * (exp (α * v) * Y (exp v)))) w =
          exp (α * w) * exp (β * w) * W (exp w) := by
      rw [hformula]
      dsimp only [W]
      rw [hexpN]
      ring
    rw [he, hwe]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) hWt
  simpa [fundamentalMatrix, Matrix.det_fin_two, ODE.wronskian] using hWlift

/-- A natural-number exponent gap gives an upper triangular regular-singular circuit block. -/
theorem exists_regularSingular_triangularization_of_nat {R : ℝ} (hR : 0 < R)
    {P Q : ℂ → ℂ} (hP : AnalyticOnNhd ℂ P (Metric.ball 0 R))
    (hQ : AnalyticOnNhd ℂ Q (Metric.ball 0 R)) {α β : ℂ} {N : ℕ}
    (hα : α * (α - 1) + P 0 * α + Q 0 = 0)
    (hβ : β * (β - 1) + P 0 * β + Q 0 = 0)
    (hsum : α + β = 1 - P 0) (hN : α - β = N) {F : Fin 2 → ℂ → ℂ}
    (hF : ∀ j, IsLiftedSolution (fun z => P z / z) (fun z => Q z / z ^ 2) R (F j))
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R) (hdet : (fundamentalMatrix F w₀).det ≠ 0) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, ∃ κ : ℂ, U.det ≠ 0 ∧ circuitMatrix F w₀ =
      U * !![exp (2 * Real.pi * I * α), κ; 0, exp (2 * Real.pi * I * α)] * U⁻¹ := by
  obtain ⟨r, hr, Y, B, c, hY, hB, hY₀, hB₀, hc, hEY, hEB⟩ :=
    ODE.exists_local_analytic_resonant_pair (hP 0 (Metric.mem_ball_self hR))
      (hQ 0 (Metric.mem_ball_self hR)) hα hβ hsum hN
  let s := min R r
  have hs : 0 < s := lt_min hR hr
  have hsR : s ≤ R := min_le_left _ _
  have hsr : s ≤ r := min_le_right _ _
  have hYs := hY.mono (Metric.ball_subset_ball hsr)
  have hBs := hB.mono (Metric.ball_subset_ball hsr)
  let G : Fin 2 → ℂ → ℂ := ![fun v => exp (α * v) * Y (exp v),
    fun v => exp (β * v) * B (exp v) + c * (v * (exp (α * v) * Y (exp v)))]
  have hG : ∀ j, IsLiftedSolution (fun z => P z / z) (fun z => Q z / z ^ 2) s (G j) := by
    intro j
    fin_cases j
    · exact isLiftedSolution_exp_mul_comp hYs (fun z hz => hEY z
        (lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_zero_right] using hz) hsr))
    · exact isLiftedSolution_exp_mul_comp_log hYs hBs hN
        (fun z hz => hEY z (hz.trans_le hsr)) (fun z hz => hEB z (hz.trans_le hsr))
  obtain ⟨v, hv, hdetG⟩ := exists_det_exp_mul_comp_log_ne_zero hs hYs hBs hY₀ hB₀ hc hN
  let eigenvalue := exp (2 * Real.pi * I * α)
  let κ := c * (2 * Real.pi * I) * eigenvalue
  have heigenvalue : exp (2 * Real.pi * I * β) = eigenvalue := by
    have he : 2 * Real.pi * I * α = 2 * Real.pi * I * β + (N : ℂ) * (2 * Real.pi * I) := by
      linear_combination (2 * Real.pi * I) * hN
    dsimp only [eigenvalue]
    rw [he, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
  have hper (γ : ℂ) (T : ℂ → ℂ) (w : ℂ) :
      exp (γ * (w + 2 * Real.pi * I)) * T (exp (w + 2 * Real.pi * I)) =
        (exp (γ * w) * T (exp w)) * exp (2 * Real.pi * I * γ) := by
    rw [mul_add, exp_add, exp_periodic, mul_comm γ (2 * Real.pi * I)]
    ring
  have hshift₀ (w : ℂ) : G 0 (w + 2 * Real.pi * I) = G 0 w * eigenvalue := hper α Y w
  have hshift₁ (w : ℂ) : G 1 (w + 2 * Real.pi * I) = G 0 w * κ + G 1 w * eigenvalue := by
    simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hper β B w, hper α Y w, heigenvalue]
    dsimp only [κ]
    ring
  have hC : ∀ w ∈ logDomain s, fundamentalMatrix G (w + 2 * Real.pi * I) =
      fundamentalMatrix G w * !![eigenvalue, κ; 0, eigenvalue] := by
    intro w hw
    have hd₀ : deriv (G 0) (w + 2 * Real.pi * I) = deriv (G 0) w * eigenvalue := by
      have he := congrArg (fun f : ℂ → ℂ => deriv f w) (funext hshift₀)
      rw [deriv_comp_add_const (G 0) (2 * Real.pi * I) w, deriv_mul_const_field] at he
      exact he
    have hd₁ : deriv (G 1) (w + 2 * Real.pi * I) =
        deriv (G 0) w * κ + deriv (G 1) w * eigenvalue := by
      have he := congrArg (fun f : ℂ → ℂ => deriv f w) (funext hshift₁)
      rw [deriv_comp_add_const (G 1) (2 * Real.pi * I) w] at he
      have hd := ((((hG 0).1 w hw).differentiableAt.hasDerivAt.mul_const κ).add
        (((hG 1).1 w hw).differentiableAt.hasDerivAt.mul_const eigenvalue)).deriv
      simp only [Pi.add_def] at hd
      rw [hd] at he
      exact he
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fundamentalMatrix, Matrix.mul_apply, Fin.sum_univ_two, hshift₀, hshift₁, hd₀, hd₁]
  have hp : AnalyticOnNhd ℂ (fun z => P z / z) (Metric.ball 0 R \ {0}) := by
    intro z hz
    exact (hP z hz.1).div analyticAt_id (by simpa only [mem_singleton_iff] using hz.2)
  have hq : AnalyticOnNhd ℂ (fun z => Q z / z ^ 2) (Metric.ball 0 R \ {0}) := by
    intro z hz
    exact (hQ z hz.1).div (analyticAt_id.pow 2)
      (pow_ne_zero _ (by simpa only [mem_singleton_iff] using hz.2))
  obtain ⟨U, hU, he⟩ := exists_conjugatingMatrix_of_local_basis hR hs hsR hp hq hF hG
    hw₀ hdet hv hdetG !![eigenvalue, κ; 0, eigenvalue] hC
  exact ⟨U, κ, hU, he⟩


/-- At resonance the logarithmic Frobenius contribution gives a triangular
circuit block. Olver, Chapter 13, §2, pp. 480–482. -/
theorem exists_regularSingular_resonant_triangularization {R : ℝ} (hR : 0 < R)
    {P Q : ℂ → ℂ} (hP : AnalyticOnNhd ℂ P (Metric.ball 0 R))
    (hQ : AnalyticOnNhd ℂ Q (Metric.ball 0 R))
    {α β : ℂ} (hα : α * (α - 1) + P 0 * α + Q 0 = 0)
    (hβ : β * (β - 1) + P 0 * β + Q 0 = 0)
    (hroots : α + β = 1 - P 0) (hres : ∃ m : ℤ, α - β = m)
    {F : Fin 2 → ℂ → ℂ}
    (hF : ∀ j, IsLiftedSolution (fun z => P z / z) (fun z => Q z / z ^ 2) R (F j))
    {w₀ : ℂ} (hw₀ : w₀ ∈ logDomain R) (hdet : (fundamentalMatrix F w₀).det ≠ 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, ∃ κ : ℂ, B.det ≠ 0 ∧ circuitMatrix F w₀ =
      B * !![exp (2 * Real.pi * I * α), κ; 0, exp (2 * Real.pi * I * α)] * B⁻¹ := by
  obtain ⟨m, hm⟩ := hres
  rcases le_total 0 m with hmpos | hmneg
  · have hc : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hmpos
    exact exists_regularSingular_triangularization_of_nat hR hP hQ hα hβ hroots
      (hm.trans hc.symm) hF hw₀ hdet
  · have hc : (((-m).toNat : ℕ) : ℂ) = -(m : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hmneg)
    have hN : β - α = (((-m).toNat : ℕ) : ℂ) := by
      rw [hc]
      linear_combination -hm
    obtain ⟨U, κ, hU, he⟩ := exists_regularSingular_triangularization_of_nat hR hP hQ
      hβ hα (by simpa only [add_comm] using hroots) hN hF hw₀ hdet
    have heigenvalue : exp (2 * Real.pi * I * β) = exp (2 * Real.pi * I * α) := by
      have hs : 2 * Real.pi * I * β = 2 * Real.pi * I * α +
          (((-m).toNat : ℕ) : ℂ) * (2 * Real.pi * I) := by
        linear_combination (2 * Real.pi * I) * hN
      rw [hs, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
    rw [heigenvalue] at he
    exact ⟨U, κ, hU, he⟩

end Complex.CircuitMonodromy
