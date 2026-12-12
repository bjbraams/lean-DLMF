/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The Meijer G function and its contours (DLMF §16.17)

## Main definitions

* `MeijerGParameters`: the ordered upper and lower parameter blocks and the numerator counts.
* `MeijerContourKind`, `MeijerGContour`, `MeijerGContour.Admissible`: the three DLMF contour
  types and their geometric admissibility.
* `meijerGKernelLog`: the Gamma-ratio kernel of DLMF 16.17.1.
* `MeijerGContourRegion`: the convergence region for each contour type.
* `MeijerGConvergesLog`, `MeijerGHasValueLog`: convergence and value of a contour integral.
* `meijerGLog`, `meijerG`: the Meijer G function on the logarithmic plane and on the
  principal nonzero plane, DLMF 16.17.1.

## Main results

* `meijerGLog_has_value`: where a convergent admissible contour exists, `meijerGLog` is the
  value of its integral.

## Implementation notes

Parameters retain their order and the numerator and denominator Gamma blocks. The logarithmic
argument is explicit: the kernel contains `exp(w s)`, so `z = exp w` and all sheets are
retained. Admissible contours have affine tails and smooth compact middle portions, separate
both pole families by winding certificates, and avoid every numerator Gamma pole. All three
DLMF contour types and their orientations are represented. Convergence is a theorem, not part
of the geometric contour certificate, and every integral value requires integrability. The
totalized choice function is used only together with an explicit convergence predicate.
Existence of contours, convergence and contour independence are in
`DLMF.GeneralizedHypergeometric.MeijerG`.
-/

public noncomputable section
open Complex Filter Set MeasureTheory
open scoped Real Topology Nat
namespace DLMF.Hypergeometric

/-- Ordered upper/lower parameter blocks and the two numerator Gamma counts. -/
structure MeijerGParameters where
  /-- The upper parameters `a₁, …, a_p`. -/
  a : List ℂ
  /-- The lower parameters `b₁, …, b_q`. -/
  b : List ℂ
  /-- The number `m` of lower parameters with a Gamma factor `Γ(bⱼ - s)` in the numerator. -/
  m : ℕ
  /-- The number `n` of upper parameters with a Gamma factor `Γ(1 - aⱼ + s)` in the numerator. -/
  n : ℕ
  deriving Inhabited

/-- The upper parameter count. -/
@[expose]
def MeijerGParameters.p (P : MeijerGParameters) : ℕ := P.a.length

/-- The lower parameter count. -/
@[expose]
def MeijerGParameters.q (P : MeijerGParameters) : ℕ := P.b.length

/-- DLMF pole separation: a_k-b_j is never a positive integer in the two numerator blocks.
Bottom-parameter collisions are permitted; the contour definition retains their multiplicities. -/
@[expose]
def MeijerGParameters.Valid (P : MeijerGParameters) : Prop :=
  P.m≤P.q ∧ P.n≤P.p ∧ ∀ a∈P.a.take P.n,∀ b∈P.b.take P.m,∀ k : ℕ,a-b≠(k:ℂ)+1

/-- The Meijer G Gamma-ratio kernel; denominator factors are entire reciprocal Gamma functions. -/
@[expose,
  dlmf 16.17.E1]
def meijerGKernelLog (P : MeijerGParameters) (w s : ℂ) : ℂ :=
  ((P.b.take P.m).map fun b => Gamma (b-s)).prod*
  ((P.a.take P.n).map fun a => Gamma (1-a+s)).prod*
  ((P.b.drop P.m).map fun b => (Gamma (1-b+s))⁻¹).prod*
  ((P.a.drop P.n).map fun a => (Gamma (a-s))⁻¹).prod*Complex.exp (s*w)

/-- Inversion swaps the numerator Gamma blocks and maps every parameter to one minus itself. -/
@[expose]
def MeijerGParameters.dual (P : MeijerGParameters) : MeijerGParameters :=
  ⟨P.b.map (fun b => 1-b),P.a.map (fun a => 1-a),P.n,P.m⟩

/-- The upper parameter count of the dual is the original lower parameter count. -/
@[simp] theorem MeijerGParameters.dual_p (P : MeijerGParameters) : P.dual.p = P.q := by
  simp [MeijerGParameters.dual, MeijerGParameters.p, MeijerGParameters.q]

/-- The lower parameter count of the dual is the original upper parameter count. -/
@[simp] theorem MeijerGParameters.dual_q (P : MeijerGParameters) : P.dual.q = P.p := by
  simp [MeijerGParameters.dual, MeijerGParameters.p, MeijerGParameters.q]

/-- Reflection preserves the Meijer G parameter validity condition. -/
theorem MeijerGParameters.Valid.dual {P : MeijerGParameters} (hP : P.Valid) : P.dual.Valid := by
  refine ⟨?_, ?_, ?_⟩
  · rw [MeijerGParameters.dual_q]
    exact hP.2.1
  · rw [MeijerGParameters.dual_p]
    exact hP.1
  · intro b hb a ha k h
    simp only [MeijerGParameters.dual, ← List.map_take, List.mem_map] at hb ha
    obtain ⟨b, hb, rfl⟩ := hb
    obtain ⟨a, ha, rfl⟩ := ha
    exact hP.2.2 a ha b hb k (by linear_combination h)

/-- The reflected Gamma blocks give the kernel with both variables negated. -/
theorem meijerGKernelLog_dual_neg (P : MeijerGParameters) (w z : ℂ) :
    meijerGKernelLog P.dual (-w) (-z) = meijerGKernelLog P w z := by
  simp only [meijerGKernelLog, MeijerGParameters.dual, ← List.map_take, ← List.map_drop,
    List.map_map, Function.comp_def, sub_neg_eq_add, ← sub_eq_add_neg, sub_sub_cancel, neg_mul_neg]
  ring

/-- A common complex parameter shift preserves the full ordered block structure. -/
@[expose]
def MeijerGParameters.shift (P : MeijerGParameters) (μ : ℂ) : MeijerGParameters :=
  {P with a:=P.a.map (·+μ),b:=P.b.map (·+μ)}

/-- A common parameter shift preserves the number of upper parameters. -/
@[simp] theorem MeijerGParameters.shift_p (P : MeijerGParameters) (μ : ℂ) :
    (P.shift μ).p = P.p := by simp [MeijerGParameters.shift, MeijerGParameters.p]

/-- A common parameter shift preserves the number of lower parameters. -/
@[simp] theorem MeijerGParameters.shift_q (P : MeijerGParameters) (μ : ℂ) :
    (P.shift μ).q = P.q := by simp [MeijerGParameters.shift, MeijerGParameters.q]

/-- A common shift of the parameters preserves the pole separation condition. -/
theorem MeijerGParameters.Valid.shift {P : MeijerGParameters} (hP : P.Valid) (μ : ℂ) :
    (P.shift μ).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · rw [MeijerGParameters.shift_q]
    exact hP.1
  · rw [MeijerGParameters.shift_p]
    exact hP.2.1
  · intro a ha b hb k h
    simp only [MeijerGParameters.shift, ← List.map_take, List.mem_map] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact hP.2.2 a ha b hb k (by linear_combination h)

/-- Translating the integration variable with all parameters changes only the exponential. -/
theorem meijerGKernelLog_shift_add (P : MeijerGParameters) (μ w z : ℂ) :
    meijerGKernelLog (P.shift μ) w (z + μ) = exp (μ * w) * meijerGKernelLog P w z := by
  simp only [meijerGKernelLog, MeijerGParameters.shift, ← List.map_take, ← List.map_drop,
    List.map_map, Function.comp_def, add_mul, exp_add,
    add_sub_add_right_eq_sub]
  have h (a : ℂ) : 1 - (a + μ) + (z + μ) = 1 - a + z := by ring
  simp only [h]
  ring

/-- The three DLMF contour geometries; loops have the orientations encoded below. -/
inductive MeijerContourKind | vertical | rightLoop | leftLoop
  deriving DecidableEq,Inhabited

/-- A smooth parameterized contour, before imposing pole and tail geometry. -/
structure MeijerGContour where
  /-- The parameterization `ℝ → ℂ` of the contour. -/
  path : ℝ→ℂ
  /-- The parameterization is continuously differentiable. -/
  smooth : ContDiff ℝ 1 path
  /-- Which of the three DLMF contour geometries the path follows. -/
  kind : MeijerContourKind

/-- The exact affine tails capture the three integration paths, rather than arbitrary
oscillatory curves with the same endpoints at infinity. -/
@[expose]
def MeijerGContour.Geometry (L : MeijerGContour) : Prop :=
  ∃ T>0,∃ u v : ℂ,
    match L.kind with
    | .vertical => (∀ t : ℝ,t≤ -T→L.path t=u+I*t) ∧ (∀ t : ℝ,T≤t→L.path t=v+I*t)
    | .rightLoop => (∀ t : ℝ,t≤ -T→L.path t=u-t) ∧ (∀ t : ℝ,T≤t→L.path t=v+t)
    | .leftLoop => (∀ t : ℝ,t≤ -T→L.path t=u+t) ∧ (∀ t : ℝ,T≤t→L.path t=v-t)

/-- Closing a vertical truncation to its right, or closing a loop truncation at infinity. -/
@[expose]
def MeijerGContour.closingIntegral (L : MeijerGContour) (f : ℂ→ℂ) (R : ℝ) : ℂ :=
  match L.kind with
  | .vertical =>
      let A : ℂ := R+I*(L.path R).im
      let B : ℂ := R+I*(L.path (-R)).im
      DLMF.Core.segmentIntegral f (L.path R) A+DLMF.Core.segmentIntegral f A B+
        DLMF.Core.segmentIntegral f B (L.path (-R))
  | _ => DLMF.Core.segmentIntegral f (L.path R) (L.path (-R))

/-- The winding number of a closed truncation, expressed as a contour integral. -/
@[expose]
def MeijerGContour.winding (L : MeijerGContour) (c : ℂ) (R : ℝ) : ℂ :=
  (2*π*I)⁻¹*((∫ t in (-R)..R,deriv L.path t/(L.path t-c))+
    L.closingIntegral (fun s => (s-c)⁻¹) R)

/-- The contour avoids every numerator Gamma pole. -/
@[expose]
def MeijerGContour.AvoidsPoles (L : MeijerGContour) (P : MeijerGParameters) : Prop :=
  (∀ b∈P.b.take P.m,∀ k : ℕ,∀ t : ℝ,L.path t≠b+k) ∧
  (∀ a∈P.a.take P.n,∀ k : ℕ,∀ t : ℝ,L.path t≠a-1-k)

/-- Winding certificates separate the two infinite pole arrays, including all repeated poles.
Vertical paths are closed to the right; right loops wind negatively, left loops positively. -/
@[expose]
def MeijerGContour.Separates (L : MeijerGContour) (P : MeijerGParameters) : Prop :=
  (∀ b∈P.b.take P.m,∀ k : ℕ,
    Tendsto (fun R : ℝ => L.winding (b+k) R) atTop
      (𝓝 (if L.kind=.leftLoop then 0 else -1))) ∧
  (∀ a∈P.a.take P.n,∀ k : ℕ,
    Tendsto (fun R : ℝ => L.winding (a-1-k) R) atTop
      (𝓝 (if L.kind=.leftLoop then 1 else 0)))

/-- The complete geometric admissibility certificate, independent of the G-kernel integral. -/
@[expose]
def MeijerGContour.Admissible (L : MeijerGContour) (P : MeijerGParameters) : Prop :=
  P.Valid ∧ L.Geometry ∧ L.AvoidsPoles P ∧ L.Separates P

/-- Sufficient convergence region in the logarithmic argument for each DLMF contour type. -/
@[expose,
  dlmf 16.17]
def MeijerGContourRegion (P : MeijerGParameters) (kind : MeijerContourKind) (w : ℂ) : Prop :=
  match kind with
  | .vertical => P.p+P.q<2*(P.m+P.n) ∧
      |w.im|<((P.m:ℝ)+P.n-((P.p:ℝ)+P.q)/2)*π
  | .rightLoop => P.p<P.q ∨ (P.p=P.q ∧ 1≤P.p ∧ w.re<0)
  | .leftLoop => P.q<P.p ∨ (P.p=P.q ∧ 1≤P.p ∧ 0<w.re)

/-- A genuine Meijer G value is a convergent, correctly normalized admissible contour integral. -/
@[expose,
  dlmf 16.17.E1]
def MeijerGHasValueLog (P : MeijerGParameters) (w v : ℂ) : Prop :=
  ∃ L : MeijerGContour,L.Admissible P ∧ MeijerGContourRegion P L.kind w ∧
    Integrable (fun t : ℝ => deriv L.path t*meijerGKernelLog P w (L.path t)) ∧
    v=(2*π*I)⁻¹*∫ t : ℝ,deriv L.path t*meijerGKernelLog P w (L.path t)

/-- Existence of an admissible convergent contour, including actual integrability. -/
@[expose]
def MeijerGConvergesLog (P : MeijerGParameters) (w : ℂ) : Prop := ∃ v,MeijerGHasValueLog P w v

/-- The defining property of `MeijerGConvergesLog`. -/
theorem meijerGConvergesLog_iff (P : MeijerGParameters) (w : ℂ) :
    MeijerGConvergesLog P w ↔ ∃ v,MeijerGHasValueLog P w v := Iff.rfl

/-- Meijer G on the logarithmic plane. Its totalized fallback is never used as convergence
evidence. -/
@[expose,
  dlmf 16.17.E1]
def meijerGLog (P : MeijerGParameters) (w : ℂ) : ℂ := by
  classical
  exact if h : ∃ v,MeijerGHasValueLog P w v then Classical.choose h else 0

/-- Principal nonzero-plane Meijer G, with log(-) branch differences kept explicit in identities. -/
@[expose]
def meijerG (P : MeijerGParameters) (z : ℂ) : ℂ := meijerGLog P (Complex.log z)

/-- The defining equation of `meijerG`. -/
theorem meijerG_def (P : MeijerGParameters) (z : ℂ) :
    meijerG P z = (meijerGLog P (Complex.log z) : ℂ) := rfl

/-- Where some admissible contour integral converges at `z = e^w`, `meijerGLog P w` is the value of
such an integral, DLMF 16.17.1. -/
@[dlmf 16.17]
theorem meijerGLog_has_value {P : MeijerGParameters} {w : ℂ} (h : MeijerGConvergesLog P w) :
    MeijerGHasValueLog P w (meijerGLog P w) := by
  unfold meijerGLog
  split_ifs with h'
  · exact Classical.choose_spec h'
  · exact False.elim (h' h)

end DLMF.Hypergeometric
