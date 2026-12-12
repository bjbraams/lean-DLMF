/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG
public import DLMF.GeneralizedHypergeometric.MeijerGResidues
import DLMF.GeneralizedHypergeometric.MeijerG
import DLMF.GeneralizedHypergeometric.MeijerGContourTransforms
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The Meijer G differential equation

Each logarithmic derivative inserts a factor of the contour variable. The Gamma recurrence
moves the left and right pole families, and the common parameter translation gives DLMF 16.21.1.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Hypergeometric

/-- A product of shifted ordinary derivatives on the logarithmic plane. -/
@[expose]
def meijerLogOperator : List ℂ→(ℂ→ℂ)→(ℂ→ℂ)
  | [],f => f
  | a::A,f => fun w => deriv (meijerLogOperator A f) w-a*meijerLogOperator A f w

/-- The Meijer differential equation on the logarithmic plane; d/dw is z*d/dz. -/
@[expose,
  dlmf 16.21.E1]
def MeijerLogEquation (P : MeijerGParameters) (f : ℂ→ℂ) (w : ℂ) : Prop :=
  meijerParity P*Complex.exp w*meijerLogOperator (P.a.map (·-1)) f w-
    meijerLogOperator P.b f w=0

/-- The product of linear factors multiplying the logarithmic Meijer kernel. -/
private def logKernelMultiplier (A : List ℂ) (s : ℂ) : ℂ :=
  (A.map fun a => s - a).prod

/-- Applying the logarithmic differential operator inserts its polynomial into the integral. -/
private theorem logOperator_meijerGLog_integral {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (A : List ℂ) {w : ℂ} (hw : MeijerGContourRegion P L.kind w) :
    let F (z : ℂ) (t : ℝ) := logKernelMultiplier A (L.path t) *
      (deriv L.path t * meijerGKernelLog P z (L.path t))
    Integrable (F w) ∧ meijerLogOperator A (meijerGLog P) w =
      (2 * (π : ℂ) * I)⁻¹ * ∫ t : ℝ, F w t := by
  induction A generalizing w with
  | nil =>
    simpa only [logKernelMultiplier, meijerLogOperator, List.map_nil, List.prod_nil, one_mul] using
      And.intro (integrable_meijerG_contour hL hw)
        (meijerGLog_eq_of_value ⟨L, hL, hw, integrable_meijerG_contour hL hw, rfl⟩)
  | cons a A ih =>
    let F (z : ℂ) (t : ℝ) := logKernelMultiplier A (L.path t) *
      (deriv L.path t * meijerGKernelLog P z (L.path t))
    let κ : ℂ := (2 * (π : ℂ) * I)⁻¹
    have hI z hz : Integrable (F z) := (ih hz).1
    have hD := integrable_and_hasDerivAt_integral_meijerContour (logKernelMultiplier A) hI hw
    have hEq : meijerLogOperator A (meijerGLog P) =ᶠ[𝓝 w] fun z => κ * ∫ t : ℝ, F z t := by
      filter_upwards [(isOpen_meijerGContourRegion P L.kind).mem_nhds hw] with z hz
      exact (ih hz).2
    have hDeriv := ((hD.2.const_mul κ).congr_of_eventuallyEq hEq).deriv
    have hF : (fun t : ℝ => logKernelMultiplier (a :: A) (L.path t) *
        (deriv L.path t * meijerGKernelLog P w (L.path t))) =
      (fun t : ℝ => L.path t * F w t - a * F w t) := by
      funext t
      simp only [F, logKernelMultiplier, List.map_cons, List.prod_cons]
      ring
    have hA := (hI w hw).const_mul a
    refine ⟨?_, ?_⟩
    · change Integrable (fun t : ℝ => logKernelMultiplier (a :: A) (L.path t) *
        (deriv L.path t * meijerGKernelLog P w (L.path t)))
      rw [hF]
      exact hD.1.sub hA
    change deriv (meijerLogOperator A (meijerGLog P)) w - a * meijerLogOperator A (meijerGLog P) w =
      κ * ∫ t : ℝ, logKernelMultiplier (a :: A) (L.path t) *
        (deriv L.path t * meijerGKernelLog P w (L.path t))
    rw [hDeriv, (ih hw).2, hF, integral_sub hD.1 hA, integral_const_mul]
    dsimp only [F, κ]
    ring

/-- Opposite parameter shifts of the two pole blocks. -/
private def movePoleBlocks (P : MeijerGParameters) (u v : ℕ) : MeijerGParameters :=
  {P with a := P.a.map (fun a => a - u), b := P.b.map (fun b => b + v)}

/-- Moving pole blocks preserves the upper parameter count. -/
@[simp] private theorem movePoleBlocks_p (P : MeijerGParameters) (u v : ℕ) :
    (movePoleBlocks P u v).p = P.p := by simp [MeijerGParameters.p, movePoleBlocks]

/-- Moving pole blocks preserves the lower parameter count. -/
@[simp] private theorem movePoleBlocks_q (P : MeijerGParameters) (u v : ℕ) :
    (movePoleBlocks P u v).q = P.q := by simp [MeijerGParameters.q, movePoleBlocks]

/-- The allowed pole displacement preserves parameter validity. -/
private theorem valid_movePoleBlocks {P : MeijerGParameters} (hP : P.Valid) (u v : ℕ) :
    (movePoleBlocks P u v).Valid := by
  refine ⟨by change P.m ≤ (movePoleBlocks P u v).q; rw [movePoleBlocks_q]; exact hP.1,
    by change P.n ≤ (movePoleBlocks P u v).p; rw [movePoleBlocks_p]; exact hP.2.1, ?_⟩
  intro x hx y hy k h
  simp only [movePoleBlocks, ← List.map_take, List.mem_map] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact hP.2.2 a ha b hb (k + u + v) (by push_cast; linear_combination h)

/-- The separated contour stays admissible under the specified pole displacement. -/
private theorem admissible_movePoleBlocks {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (u v : ℕ) : L.Admissible (movePoleBlocks P u v) := by
  have hB (x : ℂ) (hx : x ∈ (movePoleBlocks P u v).b.take (movePoleBlocks P u v).m) (k : ℕ) :
      ∃ b ∈ P.b.take P.m, x + (k : ℂ) = b + (v + k : ℕ) := by
    simp only [movePoleBlocks, ← List.map_take, List.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨b, hb, by push_cast; ring⟩
  have hA (x : ℂ) (hx : x ∈ (movePoleBlocks P u v).a.take (movePoleBlocks P u v).n) (k : ℕ) :
      ∃ a ∈ P.a.take P.n, x - 1 - (k : ℂ) = a - 1 - (u + k : ℕ) := by
    simp only [movePoleBlocks, ← List.map_take, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, by push_cast; ring⟩
  refine ⟨valid_movePoleBlocks hL.1 u v, hL.2.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x hx k t
    obtain ⟨b, hb, he⟩ := hB x hx k
    rw [he]
    exact hL.2.2.1.1 b hb _ t
  · intro x hx k t
    obtain ⟨a, ha, he⟩ := hA x hx k
    rw [he]
    exact hL.2.2.1.2 a ha _ t
  · intro x hx k
    obtain ⟨b, hb, he⟩ := hB x hx k
    rw [he]
    exact hL.2.2.2.1 b hb _
  · intro x hx k
    obtain ⟨a, ha, he⟩ := hA x hx k
    rw [he]
    exact hL.2.2.2.2 a ha _

/-- Moving the pole blocks preserves the relevant convergence region. -/
private theorem meijerGContourRegion_movePoleBlocks {P : MeijerGParameters}
    {kind : MeijerContourKind} {w : ℂ} (hw : MeijerGContourRegion P kind w) (u v : ℕ) :
    MeijerGContourRegion (movePoleBlocks P u v) kind w := by
  cases kind <;> simpa only [MeijerGContourRegion, movePoleBlocks_p, movePoleBlocks_q,
    show (movePoleBlocks P u v).m = P.m from rfl, show (movePoleBlocks P u v).n = P.n from rfl]
      using hw

/-- The top block of the moved data is the shifted upper list. -/
private theorem movePoleBlocks_top_shift (P : MeijerGParameters) :
    (movePoleBlocks P 1 0).shift 1 = movePoleBlocks P 0 1 := by
  cases P
  simp [movePoleBlocks, MeijerGParameters.shift, List.map_map, Function.comp_def]

/-- Products over an initial block and its complement recover the full product. -/
private theorem prod_map_take_mul_prod_drop (L : List ℂ) (n : ℕ) (f : ℂ → ℂ) :
    (L.map f).prod = ((L.take n).map f).prod * ((L.drop n).map f).prod := by
  rw [← List.prod_append, ← List.map_append, List.take_append_drop]

/-- Factors agreeing on the list have equal products. -/
private theorem prod_map_mul_eq_of_mem (L : List ℂ) (f g h : ℂ → ℂ)
    (he : ∀ a ∈ L, f a * g a = h a) : (L.map f).prod * (L.map g).prod = (L.map h).prod := by
  rw [← List.prod_map_mul]
  exact congrArg List.prod (List.map_congr_left he)

/-- Multiplying by the lower polynomial shifts the corresponding Gamma factors. -/
private theorem logKernelMultiplier_bottom_kernel {P : MeijerGParameters} {s : ℂ}
    (hP : P.Valid) (hS : ∀ b ∈ P.b.take P.m, b - s ≠ 0) (w : ℂ) :
    logKernelMultiplier P.b s * meijerGKernelLog P w s =
      (-1 : ℂ) ^ P.m * meijerGKernelLog (movePoleBlocks P 0 1) w s := by
  let B₁ := P.b.take P.m
  let B₂ := P.b.drop P.m
  have hN : (B₁.map fun b => s - b).prod * (B₁.map fun b => Gamma (b - s)).prod =
      (-1 : ℂ) ^ P.m * (B₁.map fun b => Gamma (b + 1 - s)).prod := by
    have H := prod_map_mul_eq_of_mem B₁ (fun b => s - b) (fun b => Gamma (b - s))
      (fun b => (-1 : ℂ) * Gamma (b + 1 - s)) (fun b hb => by
        rw [show b + 1 - s = b - s + 1 by ring, Gamma_add_one _ (hS b hb)]
        ring)
    rw [H, List.prod_map_mul, List.map_const', List.prod_replicate]
    simp [B₁, List.length_take, min_eq_left (show P.m ≤ P.b.length from hP.1)]
  have hD : (B₂.map fun b => s - b).prod * (B₂.map fun b => (Gamma (1 - b + s))⁻¹).prod =
      (B₂.map fun b => (Gamma (1 - (b + 1) + s))⁻¹).prod := by
    refine prod_map_mul_eq_of_mem B₂ _ _ _ fun b _ => ?_
    rw [show (1 - (b + 1) + s) = s - b by ring,
      show 1 - b + s = s - b + 1 by ring]
    exact (one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s - b)).symm
  simp only [logKernelMultiplier, prod_map_take_mul_prod_drop P.b P.m (fun b => s - b),
    meijerGKernelLog, movePoleBlocks, Nat.cast_zero, Nat.cast_one, sub_zero, List.map_id_fun',
    id_eq, ← List.map_take, ← List.map_drop, List.map_map, Function.comp_def]
  calc
    _ = ((B₁.map fun b => s - b).prod * (B₁.map fun b => Gamma (b - s)).prod) *
        ((B₂.map fun b => s - b).prod * (B₂.map fun b => (Gamma (1 - b + s))⁻¹).prod) *
        ((P.a.take P.n).map fun a => Gamma (1 - a + s)).prod *
        ((P.a.drop P.n).map fun a => (Gamma (a - s))⁻¹).prod * exp (s * w) := by
      dsimp only [B₁, B₂]
      ring
    _ = _ := by
      rw [hN, hD]
      dsimp only [B₁, B₂]
      ring

/-- Multiplying by the upper polynomial shifts the corresponding Gamma factors. -/
private theorem logKernelMultiplier_top_kernel {P : MeijerGParameters} {s : ℂ}
    (hS : ∀ a ∈ P.a.take P.n, 1 - a + s ≠ 0) (w : ℂ) :
    logKernelMultiplier (P.a.map (· - 1)) s * meijerGKernelLog P w s =
      (-1 : ℂ) ^ (P.p - P.n) * meijerGKernelLog (movePoleBlocks P 1 0) w s := by
  let A₁ := P.a.take P.n
  let A₂ := P.a.drop P.n
  have hN : (A₁.map fun a => s - (a - 1)).prod * (A₁.map fun a => Gamma (1 - a + s)).prod =
      (A₁.map fun a => Gamma (1 - (a - 1) + s)).prod := by
    refine prod_map_mul_eq_of_mem A₁ _ _ _ fun a ha => ?_
    rw [show s - (a - 1) = 1 - a + s by ring,
      show 1 - (a - 1) + s = 1 - a + s + 1 by ring, Gamma_add_one _ (hS a ha)]
  have hD : (A₂.map fun a => s - (a - 1)).prod * (A₂.map fun a => (Gamma (a - s))⁻¹).prod =
      (-1 : ℂ) ^ (P.p - P.n) * (A₂.map fun a => (Gamma (a - 1 - s))⁻¹).prod := by
    have H := prod_map_mul_eq_of_mem A₂ (fun a => s - (a - 1)) (fun a => (Gamma (a - s))⁻¹)
      (fun a => (-1 : ℂ) * (Gamma (a - 1 - s))⁻¹) (fun a _ => by
        have he := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a - 1 - s)
        rw [show a - 1 - s + 1 = a - s by ring] at he
        rw [he]
        ring)
    rw [H, List.prod_map_mul, List.map_const', List.prod_replicate]
    rw [show A₂.length = P.p - P.n from List.length_drop]
  simp only [logKernelMultiplier, List.map_map, Function.comp_def,
    prod_map_take_mul_prod_drop P.a P.n (fun a => s - (a - 1)),
    meijerGKernelLog, movePoleBlocks, Nat.cast_zero, Nat.cast_one, add_zero, List.map_id_fun',
    id_eq, ← List.map_take, ← List.map_drop]
  calc
    _ = ((A₁.map fun a => s - (a - 1)).prod * (A₁.map fun a => Gamma (1 - a + s)).prod) *
        ((A₂.map fun a => s - (a - 1)).prod * (A₂.map fun a => (Gamma (a - s))⁻¹).prod) *
        ((P.b.take P.m).map fun b => Gamma (b - s)).prod *
        ((P.b.drop P.m).map fun b => (Gamma (1 - b + s))⁻¹).prod * exp (s * w) := by
      dsimp only [A₁, A₂]
      ring
    _ = _ := by
      rw [hN, hD]
      dsimp only [A₁, A₂]
      ring

/-- The upper-block signs combine with the Meijer parity factor. -/
private theorem meijerParity_mul_topSign {P : MeijerGParameters} (hP : P.Valid) :
    meijerParity P * (-1 : ℂ) ^ (P.p - P.n) = (-1 : ℂ) ^ P.m := by
  have hpn := hP.2.1
  have he : (P.p : ℤ) - P.m - P.n = -(P.m : ℤ) + ((P.p - P.n : ℕ) : ℤ) := by omega
  rw [meijerParity, he, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_natCast,
    ← inv_pow, inv_neg_one, mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]

/-- A pointwise kernel identity yields the logarithmic differential equation. -/
private theorem logOperator_meijerGLog_eq_of_kernel {P Q : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (hQ : L.Admissible Q) {w : ℂ}
    (hw : MeijerGContourRegion P L.kind w) (hwQ : MeijerGContourRegion Q L.kind w)
    (A : List ℂ) (c : ℂ) (hK : ∀ t : ℝ, logKernelMultiplier A (L.path t) *
      meijerGKernelLog P w (L.path t) = c * meijerGKernelLog Q w (L.path t)) :
    meijerLogOperator A (meijerGLog P) w = c * meijerGLog Q w := by
  have hOp := (logOperator_meijerGLog_integral hL A hw).2
  have hValue : MeijerGHasValueLog Q w ((2 * (π : ℂ) * I)⁻¹ *
      ∫ t : ℝ, deriv L.path t * meijerGKernelLog Q w (L.path t)) :=
    ⟨L, hQ, hwQ, integrable_meijerG_contour hQ hwQ, rfl⟩
  have he (t : ℝ) : logKernelMultiplier A (L.path t) *
      (deriv L.path t * meijerGKernelLog P w (L.path t)) =
        c * (deriv L.path t * meijerGKernelLog Q w (L.path t)) := by
    calc
      _ = deriv L.path t * (logKernelMultiplier A (L.path t) *
        meijerGKernelLog P w (L.path t)) := by ring
      _ = _ := by rw [hK t]; ring
  rw [hOp, meijerGLog_eq_of_value hValue]
  simp_rw [he, integral_const_mul]
  ring

/-- The Meijer G differential equation, DLMF 16.21.1: wherever its integral converges, `G(e^w)`
satisfies the equation `MeijerLogEquation`, written in the logarithmic variable
(`z d/dz = d/dw`). -/
@[dlmf 16.21.E1]
theorem meijerG_log_ode {P : MeijerGParameters} {w : ℂ} (h : MeijerGConvergesLog P w) :
    MeijerLogEquation P (meijerGLog P) w := by
  obtain ⟨_, L, hL, hw, _, _⟩ := h
  let Q := movePoleBlocks P 1 0
  let R := movePoleBlocks P 0 1
  have hQ : L.Admissible Q := admissible_movePoleBlocks hL 1 0
  have hR : L.Admissible R := admissible_movePoleBlocks hL 0 1
  have hwQ : MeijerGContourRegion Q L.kind w := meijerGContourRegion_movePoleBlocks hw 1 0
  have hwR : MeijerGContourRegion R L.kind w := meijerGContourRegion_movePoleBlocks hw 0 1
  have hTop : meijerLogOperator (P.a.map (· - 1)) (meijerGLog P) w =
      (-1 : ℂ) ^ (P.p - P.n) * meijerGLog Q w := by
    refine logOperator_meijerGLog_eq_of_kernel hL hQ hw hwQ _ _ (fun t =>
      logKernelMultiplier_top_kernel (fun a ha hzero => ?_) w)
    apply hL.2.2.1.2 a ha 0 t
    simp only [Nat.cast_zero, sub_zero]
    linear_combination hzero
  have hBottom : meijerLogOperator P.b (meijerGLog P) w = (-1 : ℂ) ^ P.m * meijerGLog R w := by
    refine logOperator_meijerGLog_eq_of_kernel hL hR hw hwR _ _ (fun t =>
      logKernelMultiplier_bottom_kernel hL.1 (fun b hb hzero => ?_) w)
    apply hL.2.2.1.1 b hb 0 t
    simp only [Nat.cast_zero, add_zero]
    linear_combination -hzero
  have hConv : MeijerGConvergesLog Q w := ⟨_, L, hQ, hwQ, integrable_meijerG_contour hQ hwQ, rfl⟩
  have hShift := meijerGHasValueLog_shift 1 (meijerGLog_has_value hConv)
  rw [show Q.shift 1 = R from movePoleBlocks_top_shift P, one_mul] at hShift
  rw [MeijerLogEquation, hTop, hBottom, meijerGLog_eq_of_value hShift]
  have hsign := meijerParity_mul_topSign hL.1
  linear_combination exp w * meijerGLog Q w * hsign

end DLMF.Hypergeometric
