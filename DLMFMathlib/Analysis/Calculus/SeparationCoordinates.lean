/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Explicit cylindrical and spheroidal coordinate Laplacians

Temme, *Special Functions* (1996), §§10.1–10.2, pp. 258–268.
The coordinate derivatives use TauCeti's canonical Euclidean-coordinate API,
and the Cartesian Laplacian is Mathlib's `Laplacian.laplacian`.
-/

public noncomputable section
open Set TauCeti Laplacian Filter
open scoped Real Topology
namespace EuclideanSpace

/-- Elliptic cylinder coordinates, with positive focal distance `c` on the regular chart,
Temme §10.2.3. -/
@[expose] def ellipticCylinderCoordinates (c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![c * Real.cosh (q 0) * Real.cos (q 1),
    c * Real.sinh (q 0) * Real.sin (q 1), q 2]

/-- The defining elliptic cylinder chart, Temme §10.2.3. -/
theorem ellipticCylinderCoordinates_def (c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ellipticCylinderCoordinates c q =
      WithLp.toLp 2 ![c * Real.cosh (q 0) * Real.cos (q 1),
        c * Real.sinh (q 0) * Real.sin (q 1), q 2] := rfl

/-- Parabolic cylinder coordinates, regular away from the focal axis,
Temme §10.2.4. -/
@[expose] def parabolicCylinderCoordinates (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![((q 0) ^ 2 - (q 1) ^ 2) / 2, q 0 * q 1, q 2]

/-- The defining parabolic cylinder chart, Temme §10.2.4. -/
theorem parabolicCylinderCoordinates_def (q : EuclideanSpace ℝ (Fin 3)) :
    parabolicCylinderCoordinates q =
      WithLp.toLp 2 ![((q 0) ^ 2 - (q 1) ^ 2) / 2, q 0 * q 1, q 2] := rfl

/-- Oblate spheroidal coordinates with focal radius `c`, regular for `ξ>0`, `|η|<1`,
Temme §10.2.5. -/
@[expose] def oblateSpheroidalCoordinates (c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![c * Real.sqrt ((1 + (q 0) ^ 2) * (1 - (q 1) ^ 2)) * Real.cos (q 2),
    c * Real.sqrt ((1 + (q 0) ^ 2) * (1 - (q 1) ^ 2)) * Real.sin (q 2), c * q 0 * q 1]

/-- The defining oblate spheroidal chart, Temme §10.2.5. -/
theorem oblateSpheroidalCoordinates_def (c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    oblateSpheroidalCoordinates c q =
      WithLp.toLp 2 ![c * Real.sqrt ((1 + (q 0) ^ 2) * (1 - (q 1) ^ 2)) * Real.cos (q 2),
        c * Real.sqrt ((1 + (q 0) ^ 2) * (1 - (q 1) ^ 2)) * Real.sin (q 2), c * q 0 * q 1] := rfl

/-- The line through `x` in the coordinate direction `k`, parametrized by the `k`-th
coordinate. -/
def sepCoordinateLine {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  x + (t - x k) • EuclideanSpace.single k 1

/-- The coordinate line through `x` passes through `x` at parameter `x k`. -/
theorem sepCoordinateLine_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    sepCoordinateLine x k (x k) = x := by
  simp [sepCoordinateLine]

/-- The `k`-th coordinate of the point of parameter `t` on the `k`-th coordinate line. -/
theorem sepCoordinateLine_apply_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (t : ℝ) : sepCoordinateLine x k t k = t := by
  simp [sepCoordinateLine]

/-- The coordinate line through a point of a coordinate line is the same line. -/
theorem sepCoordinateLine_coordinateLine {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (t : ℝ) : sepCoordinateLine (sepCoordinateLine x k t) k = sepCoordinateLine x k := by
  funext s
  rw [sepCoordinateLine, sepCoordinateLine_apply_self, sepCoordinateLine, add_assoc, ← add_smul]
  congr 2
  ring

/-- The velocity of a coordinate line is the coordinate unit vector. -/
theorem hasDerivAt_coordinateLine {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (t : ℝ) : HasDerivAt (sepCoordinateLine x k) (EuclideanSpace.single k 1) t := by
  have := (((hasDerivAt_id t).sub_const (x k)).smul_const
    (EuclideanSpace.single k (1 : ℝ))).const_add x
  unfold sepCoordinateLine
  convert this using 1
  · rfl
  · exact (one_smul ℝ (EuclideanSpace.single k (1 : ℝ))).symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A first coordinate derivative is the derivative along the coordinate line. -/
theorem coordinateDeriv_singleton_eq_deriv {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → F}
    {x : EuclideanSpace ℝ (Fin n)} (k : Fin n) (hg : DifferentiableAt ℝ g x) :
    coordinateDeriv [k] g x = deriv (g ∘ sepCoordinateLine x k) (x k) := by
  have hg' : HasFDerivAt g (fderiv ℝ g x) (sepCoordinateLine x k (x k)) := by
    rw [sepCoordinateLine_self]; exact hg.hasFDerivAt
  rw [(hg'.comp_hasDerivAt (x k) (hasDerivAt_coordinateLine x k (x k))).deriv]
  simp [coordinateDeriv_cons]

/-- A pure second coordinate derivative is the second derivative along the coordinate
line. -/
theorem coordinateDeriv_pair_eq_deriv_deriv {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → F}
    {x : EuclideanSpace ℝ (Fin n)} (k : Fin n) (hg : ContDiffAt ℝ 2 g x) :
    coordinateDeriv [k, k] g x = deriv (deriv (g ∘ sepCoordinateLine x k)) (x k) := by
  have h1 : DifferentiableAt ℝ (coordinateDeriv [k] g) x := by
    have := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2 := this.clm_apply (differentiableAt_const (EuclideanSpace.single k (1 : ℝ)))
    simpa [funext fun y => coordinateDeriv_cons k [] g y] using h2
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hline : Tendsto (sepCoordinateLine x k) (𝓝 (x k)) (𝓝 x) := by
    have := (hasDerivAt_coordinateLine x k (x k)).continuousAt.tendsto
    rwa [sepCoordinateLine_self] at this
  have heq : coordinateDeriv [k] g ∘ sepCoordinateLine x k =ᶠ[𝓝 (x k)]
      deriv (g ∘ sepCoordinateLine x k) := by
    filter_upwards [hline.eventually hev] with t ht
    rw [Function.comp_apply, coordinateDeriv_singleton_eq_deriv k ht,
      sepCoordinateLine_coordinateLine]
    simp [sepCoordinateLine]
  have : coordinateDeriv [k, k] g x = coordinateDeriv [k] (coordinateDeriv [k] g) x := by
    rw [coordinateDeriv_cons, coordinateDeriv_cons]; simp
  rw [this, coordinateDeriv_singleton_eq_deriv k h1, heq.deriv_eq]

/-- First-order chain rule for a coordinate derivative of a composite. -/
theorem coordinateDeriv_comp_singleton {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → F}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {q : EuclideanSpace ℝ (Fin n)}
    (k : Fin n) (hu : DifferentiableAt ℝ u (φ q)) (hφ : DifferentiableAt ℝ φ q) :
    coordinateDeriv [k] (u ∘ φ) q = fderiv ℝ u (φ q) (coordinateDeriv [k] φ q) := by
  simp [coordinateDeriv_cons, fderiv_comp q hu hφ]

/-- A `C²` function has a differentiable first coordinate derivative. -/
theorem differentiableAt_coordinateDeriv_singleton {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → F}
    {x : EuclideanSpace ℝ (Fin n)} (k : Fin n) (hg : ContDiffAt ℝ 2 g x) :
    DifferentiableAt ℝ (coordinateDeriv [k] g) x := by
  have := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := this.clm_apply (differentiableAt_const (EuclideanSpace.single k (1 : ℝ)))
  simpa [funext fun y => coordinateDeriv_cons k [] g y] using h2

/-- Second-order chain rule for a pure second coordinate derivative of a composite. -/
theorem coordinateDeriv_comp_pair {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → F}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {q : EuclideanSpace ℝ (Fin n)}
    (k : Fin n) (hu : ContDiffAt ℝ 2 u (φ q)) (hφ : ContDiffAt ℝ 2 φ q) :
    coordinateDeriv [k, k] (u ∘ φ) q =
      iteratedFDeriv ℝ 2 u (φ q) ![coordinateDeriv [k] φ q, coordinateDeriv [k] φ q] +
        fderiv ℝ u (φ q) (coordinateDeriv [k, k] φ q) := by
  have hφd : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ φ x :=
    (hφ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hud : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ u (φ x) :=
    hφ.continuousAt.tendsto.eventually
      ((hu.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num))
  have heq : coordinateDeriv [k] (u ∘ φ) =ᶠ[𝓝 q]
      fun x => fderiv ℝ u (φ x) (coordinateDeriv [k] φ x) := by
    filter_upwards [hφd, hud] with x h1 h2
    exact coordinateDeriv_comp_singleton k h2 h1
  have hc : DifferentiableAt ℝ (fun x => fderiv ℝ u (φ x)) q :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).comp q
      (hφ.differentiableAt (by norm_num))
  rw [coordinateDeriv_cons, heq.fderiv_eq,
    fderiv_clm_apply hc (differentiableAt_coordinateDeriv_singleton k hφ),
    show (fun x => fderiv ℝ u (φ x)) = fderiv ℝ u ∘ φ from rfl,
    fderiv_comp q ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (hφ.differentiableAt (by norm_num)), iteratedFDeriv_two_apply, coordinateDeriv_cons k [k]]
  simp only [add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.flip_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [add_comm, coordinateDeriv_cons k [] φ q, coordinateDeriv_nil]

/-- The Laplacian computed from an orthogonal (not necessarily normalized) basis. -/
theorem _root_.InnerProductSpace.laplacian_eq_sum_orthogonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (f : E → F) (x : E) (v : ι → E) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i)
    (hv : ∀ i j, inner ℝ (v i) (v j) = if i = j then s i else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ E) :
    Δ f x = ∑ i, (s i)⁻¹ • iteratedFDeriv ℝ 2 f x ![v i, v i] := by
  set w : ι → E := fun i => (Real.sqrt (s i))⁻¹ • v i
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [w, real_inner_smul_left, real_inner_smul_right, hv]
    split_ifs with h
    · subst h
      have := Real.sq_sqrt (hs i).le
      have := Real.sqrt_pos.2 (hs i)
      field_simp
      linarith
    · simp
  set b := (basisOfOrthonormalOfCardEqFinrank hw hcard).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hw)
  have hb : ∀ i, b i = w i := fun i => by
    simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsmul : ![w i, w i] = fun j => (Real.sqrt (s i))⁻¹ • ![v i, v i] j := by
    ext j; fin_cases j <;> rfl
  rw [hb, hsmul, ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [inv_pow, Real.sq_sqrt (hs i).le]

/-- The Laplacian in orthogonal coordinates: if the coordinate vectors of a `C²` chart are
orthogonal with squared lengths `s k`, and the second coordinate derivatives of the chart
decompose along them with coefficients `c k j`, then the Laplacian is expressed by coordinate
derivatives of the pulled-back function. -/
theorem laplacian_eq_sum_of_orthogonal_chart {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → F}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {q : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (φ q)) (hφ : ContDiffAt ℝ 2 φ q) (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i)
    (horth : ∀ i j, inner ℝ (coordinateDeriv [i] φ q) (coordinateDeriv [j] φ q) =
      if i = j then s i else 0)
    (c : Fin n → Fin n → ℝ)
    (hc : ∀ k, coordinateDeriv [k, k] φ q = ∑ j, c k j • coordinateDeriv [j] φ q) :
    Δ u (φ q) = ∑ k, (s k)⁻¹ • (coordinateDeriv [k, k] (u ∘ φ) q -
      ∑ j, c k j • coordinateDeriv [j] (u ∘ φ) q) := by
  rw [InnerProductSpace.laplacian_eq_sum_orthogonal u (φ q) (fun k => coordinateDeriv [k] φ q)
    s hs horth (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordinateDeriv_comp_pair k hu hφ, hc, map_sum]
  simp only [map_smul, ← coordinateDeriv_comp_singleton _ (hu.differentiableAt (by norm_num))
    (hφ.differentiableAt (by norm_num))]
  abel_nf

/-- The coordinates of the points of a coordinate line. -/
theorem sepCoordinateLine_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k j : Fin n) (t : ℝ) :
    sepCoordinateLine x k t j = if j = k then t else x j := by
  by_cases h : j = k
  · subst h; simp [sepCoordinateLine]
  · simp [sepCoordinateLine, h]

/-- A curve in `ℝ³` given by three differentiable coordinate functions is differentiable. -/
theorem hasDerivAt_toLp_three {A B C : ℝ → ℝ} {A' B' C' t : ℝ} (hA : HasDerivAt A A' t)
    (hB : HasDerivAt B B' t) (hC : HasDerivAt C C' t) :
    HasDerivAt (fun s => (WithLp.toLp 2 ![A s, B s, C s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![A', B', C']) t := by
  have hv : HasDerivAt (fun s => ![A s, B s, C s]) ![A', B', C'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    t hv

/-- The inner product of two vectors of `ℝ³` given by coordinates. -/
theorem inner_toLp_three (a b c d e f : ℝ) :
    inner ℝ (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![d, e, f]) =
      a * d + b * e + c * f := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- A map into `ℝ³` with three `C²` coordinate functions is `C²`. -/
theorem contDiffAt_toLp_three {A B C : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B x)
    (hC : ContDiffAt ℝ 2 C x) :
    ContDiffAt ℝ 2 (fun p => (WithLp.toLp 2 ![A p, B p, C p] : EuclideanSpace ℝ (Fin 3))) x := by
  have hv : ContDiffAt ℝ 2 (fun p => ![A p, B p, C p]) x := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp x hv

/-- The coordinate functions of `ℝⁿ` are smooth. -/
theorem contDiff_apply_coord {n : ℕ} (i : Fin n) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin n) => p i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

/-- The first and pure second coordinate derivatives of a `C²` chart, read off from the
derivatives along a coordinate line. -/
theorem coordinateDeriv_of_hasDerivAt_line {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {q : EuclideanSpace ℝ (Fin n)}
    (k : Fin n) (hφ : ContDiffAt ℝ 2 φ q) {γ' : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)}
    (h1 : ∀ᶠ t in 𝓝 (q k), HasDerivAt (φ ∘ sepCoordinateLine q k) (γ' t) t)
    (h2 : HasDerivAt γ' v (q k)) :
    coordinateDeriv [k] φ q = γ' (q k) ∧ coordinateDeriv [k, k] φ q = v := by
  refine ⟨?_, ?_⟩
  · rw [coordinateDeriv_singleton_eq_deriv k (hφ.differentiableAt (by norm_num)),
      h1.self_of_nhds.deriv]
  · rw [coordinateDeriv_pair_eq_deriv_deriv k hφ]
    have : deriv (φ ∘ sepCoordinateLine q k) =ᶠ[𝓝 (q k)] γ' := h1.mono fun t ht => ht.deriv
    rw [this.deriv_eq, h2.deriv]

/-- The cylindrical-coordinate Laplacian off the axis, Temme §10.2.1.
-/
theorem laplacian_cylindricalCoordinates
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (q : EuclideanSpace ℝ (Fin 3))
    (hq : 0 < q 0)
    (hu : ContDiffAt ℝ 2 u
      (WithLp.toLp 2 ![q 0 * Real.cos (q 1), q 0 * Real.sin (q 1), q 2])) :
    let φ := fun p : EuclideanSpace ℝ (Fin 3) =>
      WithLp.toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), p 2]
    let U := u ∘ φ
    laplacian u (φ q) = coordinateDeriv [0, 0] U q +
      coordinateDeriv [0] U q / q 0 + coordinateDeriv [1, 1] U q / (q 0 : ℂ) ^ 2 +
        coordinateDeriv [2, 2] U q := by
  intro φ U
  have hc0 := contDiff_apply_coord (n := 3) 0 (m := 2)
  have hc1 := contDiff_apply_coord (n := 3) 1 (m := 2)
  have hc2 := contDiff_apply_coord (n := 3) 2 (m := 2)
  have hφ : ContDiffAt ℝ 2 φ q := contDiffAt_toLp_three (hc0.mul hc1.cos).contDiffAt
    (hc0.mul hc1.sin).contDiffAt hc2.contDiffAt
  obtain ⟨ha0, hb0⟩ := coordinateDeriv_of_hasDerivAt_line 0 hφ
    (γ' := fun _ => WithLp.toLp 2 ![Real.cos (q 1), Real.sin (q 1), 0])
    (v := WithLp.toLp 2 ![0, 0, 0])
    (Eventually.of_forall fun t => by
      have : φ ∘ sepCoordinateLine q 0 =
          fun s => WithLp.toLp 2 ![s * Real.cos (q 1), s * Real.sin (q 1), q 2] := by
        funext s; simp [φ, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three (by simpa using (hasDerivAt_id t).mul_const (Real.cos (q 1)))
        (by simpa using (hasDerivAt_id t).mul_const (Real.sin (q 1))) (hasDerivAt_const _ _))
    (hasDerivAt_toLp_three (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _))
  obtain ⟨ha1, hb1⟩ := coordinateDeriv_of_hasDerivAt_line 1 hφ
    (γ' := fun t => WithLp.toLp 2 ![-(q 0 * Real.sin t), q 0 * Real.cos t, 0])
    (Eventually.of_forall fun t => by
      have : φ ∘ sepCoordinateLine q 1 =
          fun s => WithLp.toLp 2 ![q 0 * Real.cos s, q 0 * Real.sin s, q 2] := by
        funext s; simp [φ, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three (by simpa using ((Real.hasDerivAt_cos t).const_mul (q 0)))
        ((Real.hasDerivAt_sin t).const_mul (q 0)) (hasDerivAt_const _ _))
    (hasDerivAt_toLp_three ((Real.hasDerivAt_sin (q 1)).const_mul (q 0)).neg
      (by simpa using ((Real.hasDerivAt_cos (q 1)).const_mul (q 0))) (hasDerivAt_const _ _))
  obtain ⟨ha2, hb2⟩ := coordinateDeriv_of_hasDerivAt_line 2 hφ
    (γ' := fun _ => WithLp.toLp 2 ![0, 0, 1]) (v := WithLp.toLp 2 ![0, 0, 0])
    (Eventually.of_forall fun t => by
      have : φ ∘ sepCoordinateLine q 2 =
          fun s => WithLp.toLp 2 ![q 0 * Real.cos (q 1), q 0 * Real.sin (q 1), s] := by
        funext s; simp [φ, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three (hasDerivAt_const _ _) (hasDerivAt_const _ _)
        (hasDerivAt_id t))
    (hasDerivAt_toLp_three (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _))
  have hsc := Real.sin_sq_add_cos_sq (q 1)
  have key := laplacian_eq_sum_of_orthogonal_chart hu hφ ![1, q 0 ^ 2, 1]
    (fun i => by fin_cases i <;> simp [hq])
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp only [ha0, ha1, ha2, inner_toLp_three] <;> norm_num <;> nlinarith)
    ![![0, 0, 0], ![-q 0, 0, 0], ![0, 0, 0]]
    (fun k => by
      fin_cases k <;> ext i <;> fin_cases i <;>
        simp [ha0, ha1, ha2, hb0, hb1, hb2, Fin.sum_univ_three])
  rw [key]
  simp [Fin.sum_univ_three, Complex.real_smul]
  have : (q 0 : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  ring

/-- The spherical-coordinate Laplacian away from the polar axes,
Temme §10.2.2. -/
theorem laplacian_sphericalCoordinates
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (q : EuclideanSpace ℝ (Fin 3))
    (hr : 0 < q 0) (hθ : q 1 ∈ Ioo (0 : ℝ) Real.pi)
    (hu : ContDiffAt ℝ 2 u
      (WithLp.toLp 2 ![q 0 * Real.sin (q 1) * Real.cos (q 2),
        q 0 * Real.sin (q 1) * Real.sin (q 2), q 0 * Real.cos (q 1)])) :
    let φ := fun p : EuclideanSpace ℝ (Fin 3) =>
      WithLp.toLp 2 ![p 0 * Real.sin (p 1) * Real.cos (p 2),
        p 0 * Real.sin (p 1) * Real.sin (p 2), p 0 * Real.cos (p 1)]
    let U := u ∘ φ
    laplacian u (φ q) = coordinateDeriv [0, 0] U q +
      2 * coordinateDeriv [0] U q / q 0 +
        (coordinateDeriv [1, 1] U q +
          (Real.cos (q 1) / Real.sin (q 1) : ℝ) * coordinateDeriv [1] U q +
          coordinateDeriv [2, 2] U q / (Real.sin (q 1) : ℂ) ^ 2) / (q 0 : ℂ) ^ 2 := by
  intro φ U
  have hc0 := contDiff_apply_coord (n := 3) 0 (m := 2)
  have hc1 := contDiff_apply_coord (n := 3) 1 (m := 2)
  have hc2 := contDiff_apply_coord (n := 3) 2 (m := 2)
  have hφ : ContDiffAt ℝ 2 φ q := contDiffAt_toLp_three
    ((hc0.mul hc1.sin).mul hc2.cos).contDiffAt ((hc0.mul hc1.sin).mul hc2.sin).contDiffAt
    (hc0.mul hc1.cos).contDiffAt
  obtain ⟨ha0, hb0⟩ := coordinateDeriv_of_hasDerivAt_line 0 hφ
    (γ' := fun _ => WithLp.toLp 2 ![Real.sin (q 1) * Real.cos (q 2),
      Real.sin (q 1) * Real.sin (q 2), Real.cos (q 1)])
    (v := WithLp.toLp 2 ![0, 0, 0])
    (Eventually.of_forall fun t => by
      have : φ ∘ sepCoordinateLine q 0 =
          fun s => WithLp.toLp 2 ![s * Real.sin (q 1) * Real.cos (q 2),
          s * Real.sin (q 1) * Real.sin (q 2), s * Real.cos (q 1)] := by
        funext s; simp [φ, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three
        (by simpa using ((hasDerivAt_id t).mul_const (Real.sin (q 1))).mul_const (Real.cos (q 2)))
        (by simpa using ((hasDerivAt_id t).mul_const (Real.sin (q 1))).mul_const (Real.sin (q 2)))
        (by simpa using (hasDerivAt_id t).mul_const (Real.cos (q 1))))
    (hasDerivAt_toLp_three (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _))
  obtain ⟨ha1, hb1⟩ := coordinateDeriv_of_hasDerivAt_line 1 hφ
    (γ' := fun t => WithLp.toLp 2 ![q 0 * Real.cos t * Real.cos (q 2),
      q 0 * Real.cos t * Real.sin (q 2), -(q 0 * Real.sin t)])
    (v := WithLp.toLp 2 ![-(q 0 * Real.sin (q 1)) * Real.cos (q 2),
      -(q 0 * Real.sin (q 1)) * Real.sin (q 2), -(q 0 * Real.cos (q 1))])
    (Eventually.of_forall fun t => by
      have : φ ∘ sepCoordinateLine q 1 = fun s => WithLp.toLp 2 ![q 0 * Real.sin s * Real.cos (q 2),
          q 0 * Real.sin s * Real.sin (q 2), q 0 * Real.cos s] := by
        funext s; simp [φ, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three (((Real.hasDerivAt_sin t).const_mul (q 0)).mul_const _)
        (((Real.hasDerivAt_sin t).const_mul (q 0)).mul_const _)
        (by simpa using (Real.hasDerivAt_cos t).const_mul (q 0)))
    (hasDerivAt_toLp_three
      (by simpa using ((Real.hasDerivAt_cos (q 1)).const_mul (q 0)).mul_const (Real.cos (q 2)))
      (by simpa using ((Real.hasDerivAt_cos (q 1)).const_mul (q 0)).mul_const (Real.sin (q 2)))
      ((Real.hasDerivAt_sin (q 1)).const_mul (q 0)).neg)
  obtain ⟨ha2, hb2⟩ := coordinateDeriv_of_hasDerivAt_line 2 hφ
    (γ' := fun t => WithLp.toLp 2 ![-(q 0 * Real.sin (q 1) * Real.sin t),
      q 0 * Real.sin (q 1) * Real.cos t, 0])
    (v := WithLp.toLp 2 ![-(q 0 * Real.sin (q 1) * Real.cos (q 2)),
      -(q 0 * Real.sin (q 1) * Real.sin (q 2)), 0])
    (Eventually.of_forall fun t => by
      have : φ ∘ sepCoordinateLine q 2 = fun s => WithLp.toLp 2 ![q 0 * Real.sin (q 1) * Real.cos s,
          q 0 * Real.sin (q 1) * Real.sin s, q 0 * Real.cos (q 1)] := by
        funext s; simp [φ, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three
        (by simpa using (Real.hasDerivAt_cos t).const_mul (q 0 * Real.sin (q 1)))
        ((Real.hasDerivAt_sin t).const_mul _) (hasDerivAt_const _ _))
    (hasDerivAt_toLp_three ((Real.hasDerivAt_sin (q 2)).const_mul (q 0 * Real.sin (q 1))).neg
      (by simpa using (Real.hasDerivAt_cos (q 2)).const_mul (q 0 * Real.sin (q 1)))
      (hasDerivAt_const _ _))
  have hs : 0 < Real.sin (q 1) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hr0 := hr.ne'
  have hs0 := hs.ne'
  have key := laplacian_eq_sum_of_orthogonal_chart hu hφ
    ![1, q 0 ^ 2, q 0 ^ 2 * Real.sin (q 1) ^ 2]
    (fun i => by fin_cases i <;> simp <;> positivity)
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp only [ha0, ha1, ha2, inner_toLp_three] <;> norm_num <;>
        ring_nf <;> simp only [Real.cos_sq'] <;> ring_nf)
    ![![0, 0, 0], ![-q 0, 0, 0],
      ![-(q 0 * Real.sin (q 1) ^ 2), -(Real.sin (q 1) * Real.cos (q 1)), 0]]
    (fun k => by
      fin_cases k <;> ext i <;> fin_cases i <;>
        simp [ha0, ha1, ha2, hb0, hb1, hb2, Fin.sum_univ_three] <;>
        ring_nf <;> simp only [Real.cos_sq'] <;> ring_nf)
  rw [key]
  simp [Fin.sum_univ_three, Complex.real_smul]
  have : (q 0 : ℂ) ≠ 0 := by exact_mod_cast hr0
  have : Complex.sin (q 1 : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hs0
  field_simp
  ring

/-- The elliptic-cylinder Laplacian, Temme §10.2.3. -/
theorem laplacian_ellipticCylinderCoordinates {c : ℝ} (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (q : EuclideanSpace ℝ (Fin 3))
    (hq : 0 < Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2)
    (hu : ContDiffAt ℝ 2 u (ellipticCylinderCoordinates c q)) :
    let U := u ∘ ellipticCylinderCoordinates c
    laplacian u (ellipticCylinderCoordinates c q) =
      (coordinateDeriv [0, 0] U q + coordinateDeriv [1, 1] U q) /
        (c ^ 2 * (Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2) : ℝ) +
          coordinateDeriv [2, 2] U q := by
  intro U
  have hc0 := contDiff_apply_coord (n := 3) 0 (m := 2)
  have hc1 := contDiff_apply_coord (n := 3) 1 (m := 2)
  have hc2 := contDiff_apply_coord (n := 3) 2 (m := 2)
  have hφ : ContDiffAt ℝ 2 (ellipticCylinderCoordinates c) q := by
    unfold ellipticCylinderCoordinates
    exact contDiffAt_toLp_three ((hc0.cosh.const_smul c).mul hc1.cos).contDiffAt
      ((hc0.sinh.const_smul c).mul hc1.sin).contDiffAt hc2.contDiffAt
  obtain ⟨ha0, hb0⟩ := coordinateDeriv_of_hasDerivAt_line 0 hφ
    (γ' := fun t => WithLp.toLp 2
      ![c * Real.sinh t * Real.cos (q 1), c * Real.cosh t * Real.sin (q 1), 0])
    (v := WithLp.toLp 2
      ![c * Real.cosh (q 0) * Real.cos (q 1), c * Real.sinh (q 0) * Real.sin (q 1), 0])
    (Eventually.of_forall fun t => by
      have : ellipticCylinderCoordinates c ∘ sepCoordinateLine q 0 = fun s => WithLp.toLp 2
          ![c * Real.cosh s * Real.cos (q 1), c * Real.sinh s * Real.sin (q 1), q 2] := by
        funext s; simp [ellipticCylinderCoordinates_def, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three (((Real.hasDerivAt_cosh t).const_mul c).mul_const _)
        (((Real.hasDerivAt_sinh t).const_mul c).mul_const _) (hasDerivAt_const _ _))
    (hasDerivAt_toLp_three (((Real.hasDerivAt_sinh (q 0)).const_mul c).mul_const _)
      (((Real.hasDerivAt_cosh (q 0)).const_mul c).mul_const _) (hasDerivAt_const _ _))
  obtain ⟨ha1, hb1⟩ := coordinateDeriv_of_hasDerivAt_line 1 hφ
    (γ' := fun t => WithLp.toLp 2
      ![-(c * Real.cosh (q 0) * Real.sin t), c * Real.sinh (q 0) * Real.cos t, 0])
    (v := WithLp.toLp 2
      ![-(c * Real.cosh (q 0) * Real.cos (q 1)), -(c * Real.sinh (q 0) * Real.sin (q 1)), 0])
    (Eventually.of_forall fun t => by
      have : ellipticCylinderCoordinates c ∘ sepCoordinateLine q 1 = fun s => WithLp.toLp 2
          ![c * Real.cosh (q 0) * Real.cos s, c * Real.sinh (q 0) * Real.sin s, q 2] := by
        funext s; simp [ellipticCylinderCoordinates_def, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three
        (by simpa using (Real.hasDerivAt_cos t).const_mul (c * Real.cosh (q 0)))
        ((Real.hasDerivAt_sin t).const_mul _) (hasDerivAt_const _ _))
    (hasDerivAt_toLp_three ((Real.hasDerivAt_sin (q 1)).const_mul (c * Real.cosh (q 0))).neg
      (by simpa using (Real.hasDerivAt_cos (q 1)).const_mul (c * Real.sinh (q 0)))
      (hasDerivAt_const _ _))
  obtain ⟨ha2, hb2⟩ := coordinateDeriv_of_hasDerivAt_line 2 hφ
    (γ' := fun _ => WithLp.toLp 2 ![0, 0, 1]) (v := WithLp.toLp 2 ![0, 0, 0])
    (Eventually.of_forall fun t => by
      have : ellipticCylinderCoordinates c ∘ sepCoordinateLine q 2 = fun s => WithLp.toLp 2
          ![c * Real.cosh (q 0) * Real.cos (q 1), c * Real.sinh (q 0) * Real.sin (q 1), s] := by
        funext s; simp [ellipticCylinderCoordinates_def, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three (hasDerivAt_const _ _) (hasDerivAt_const _ _)
        (hasDerivAt_id t))
    (hasDerivAt_toLp_three (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _))
  have hh0 : 0 < c ^ 2 * (Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2) := by positivity
  have hh1 : c ^ 2 * (Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2) ≠ 0 := hh0.ne'
  have hq' := hq.ne'
  have key := laplacian_eq_sum_of_orthogonal_chart hu hφ
    ![c ^ 2 * (Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2),
      c ^ 2 * (Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2), 1]
    (fun i => by fin_cases i <;> simp [hh0])
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp only [ha0, ha1, ha2, inner_toLp_three] <;> norm_num <;>
        ring_nf <;> simp only [Real.cosh_sq, Real.cos_sq'] <;> ring_nf)
    ![![Real.sinh (q 0) * Real.cosh (q 0) / (Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2),
        -(Real.sin (q 1) * Real.cos (q 1)) / (Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2), 0],
      ![-(Real.sinh (q 0) * Real.cosh (q 0)) / (Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2),
        Real.sin (q 1) * Real.cos (q 1) / (Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2), 0],
      ![0, 0, 0]]
    (fun k => by
      fin_cases k <;> ext i <;> fin_cases i <;>
        simp [ha0, ha1, ha2, hb0, hb1, hb2, Fin.sum_univ_three] <;> field_simp <;>
        ring_nf <;> simp only [Real.cosh_sq, Real.cos_sq'] <;> ring_nf)
  rw [key]
  simp [Fin.sum_univ_three, Complex.real_smul]
  have : ((c ^ 2 * (Real.sinh (q 0) ^ 2 + Real.sin (q 1) ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh1
  field_simp
  ring

/-- The parabolic-cylinder Laplacian, Temme §10.2.4. -/
theorem laplacian_parabolicCylinderCoordinates
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (q : EuclideanSpace ℝ (Fin 3))
    (hq : 0 < (q 0) ^ 2 + (q 1) ^ 2)
    (hu : ContDiffAt ℝ 2 u (parabolicCylinderCoordinates q)) :
    let U := u ∘ parabolicCylinderCoordinates
    laplacian u (parabolicCylinderCoordinates q) =
      (coordinateDeriv [0, 0] U q + coordinateDeriv [1, 1] U q) /
        ((q 0) ^ 2 + (q 1) ^ 2 : ℝ) + coordinateDeriv [2, 2] U q := by
  intro U
  have hc0 := contDiff_apply_coord (n := 3) 0 (m := 2)
  have hc1 := contDiff_apply_coord (n := 3) 1 (m := 2)
  have hc2 := contDiff_apply_coord (n := 3) 2 (m := 2)
  have hφ : ContDiffAt ℝ 2 parabolicCylinderCoordinates q := by
    unfold parabolicCylinderCoordinates
    exact contDiffAt_toLp_three (((hc0.pow 2).sub (hc1.pow 2)).div_const 2).contDiffAt
      (hc0.mul hc1).contDiffAt hc2.contDiffAt
  obtain ⟨ha0, hb0⟩ := coordinateDeriv_of_hasDerivAt_line 0 hφ
    (γ' := fun t => WithLp.toLp 2 ![t, q 1, 0]) (v := WithLp.toLp 2 ![1, 0, 0])
    (Eventually.of_forall fun t => by
      have : parabolicCylinderCoordinates ∘ sepCoordinateLine q 0 =
          fun s => WithLp.toLp 2 ![(s ^ 2 - q 1 ^ 2) / 2, s * q 1, q 2] := by
        funext s; simp [parabolicCylinderCoordinates_def, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three
        (by convert ((hasDerivAt_pow 2 t).sub_const (q 1 ^ 2)).div_const 2 using 1; ring)
        (by simpa using (hasDerivAt_id t).mul_const (q 1)) (hasDerivAt_const _ _))
    (hasDerivAt_toLp_three (hasDerivAt_id _) (hasDerivAt_const _ _) (hasDerivAt_const _ _))
  obtain ⟨ha1, hb1⟩ := coordinateDeriv_of_hasDerivAt_line 1 hφ
    (γ' := fun t => WithLp.toLp 2 ![-t, q 0, 0]) (v := WithLp.toLp 2 ![-1, 0, 0])
    (Eventually.of_forall fun t => by
      have : parabolicCylinderCoordinates ∘ sepCoordinateLine q 1 =
          fun s => WithLp.toLp 2 ![(q 0 ^ 2 - s ^ 2) / 2, q 0 * s, q 2] := by
        funext s; simp [parabolicCylinderCoordinates_def, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three
        (by convert ((hasDerivAt_pow 2 t).const_sub (q 0 ^ 2)).div_const 2 using 1; ring)
        (by simpa using (hasDerivAt_id t).const_mul (q 0)) (hasDerivAt_const _ _))
    (hasDerivAt_toLp_three (hasDerivAt_id _).neg (hasDerivAt_const _ _) (hasDerivAt_const _ _))
  obtain ⟨ha2, hb2⟩ := coordinateDeriv_of_hasDerivAt_line 2 hφ
    (γ' := fun _ => WithLp.toLp 2 ![0, 0, 1]) (v := WithLp.toLp 2 ![0, 0, 0])
    (Eventually.of_forall fun t => by
      have : parabolicCylinderCoordinates ∘ sepCoordinateLine q 2 =
          fun s => WithLp.toLp 2 ![(q 0 ^ 2 - q 1 ^ 2) / 2, q 0 * q 1, s] := by
        funext s; simp [parabolicCylinderCoordinates_def, sepCoordinateLine_apply]
      rw [this]
      exact hasDerivAt_toLp_three (hasDerivAt_const _ _) (hasDerivAt_const _ _)
        (hasDerivAt_id t))
    (hasDerivAt_toLp_three (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _))
  set r := q 0 ^ 2 + q 1 ^ 2
  have hr0 : r ≠ 0 := hq.ne'
  have key := laplacian_eq_sum_of_orthogonal_chart hu hφ ![r, r, 1]
    (fun i => by fin_cases i <;> simp [hq])
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp only [ha0, ha1, ha2, inner_toLp_three] <;> norm_num <;> ring)
    ![![q 0 / r, -q 1 / r, 0], ![-q 0 / r, q 1 / r, 0], ![0, 0, 0]]
    (fun k => by
      fin_cases k <;> ext i <;> fin_cases i <;>
        simp [ha0, ha1, ha2, hb0, hb1, hb2, Fin.sum_univ_three] <;> field_simp <;> ring)
  rw [key]
  simp [Fin.sum_univ_three, Complex.real_smul]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  field_simp
  ring

/-- Derivative of the square root of a positive quadratic `a + b s²`. -/
theorem hasDerivAt_sqrt_quadratic (a b t : ℝ) (h : 0 < a + b * t ^ 2) :
    HasDerivAt (fun s => Real.sqrt (a + b * s ^ 2)) (b * t / Real.sqrt (a + b * t ^ 2)) t := by
  have h1 := (((hasDerivAt_pow 2 t).const_mul b).const_add a).sqrt h.ne'
  convert h1 using 1
  have := Real.sqrt_pos.2 h
  field_simp
  ring

/-- Derivative of `b s / √(a + b s²)` where the quadratic is positive. -/
theorem hasDerivAt_mul_div_sqrt_quadratic (a b t : ℝ) (h : 0 < a + b * t ^ 2) :
    HasDerivAt (fun s => b * s / Real.sqrt (a + b * s ^ 2))
      (a * b / ((a + b * t ^ 2) * Real.sqrt (a + b * t ^ 2))) t := by
  have hs := Real.sqrt_pos.2 h
  have h1 := ((hasDerivAt_id t).const_mul b).div (hasDerivAt_sqrt_quadratic a b t h) hs.ne'
  convert h1 using 1
  · rfl
  have h2 := Real.sq_sqrt h.le
  simp only [id]
  field_simp
  rw [h2]
  ring

/-- The oblate-spheroidal Laplacian on its regular chart,
Temme §10.2.5. -/
theorem laplacian_oblateSpheroidalCoordinates {c : ℝ} (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (q : EuclideanSpace ℝ (Fin 3))
    (hξ : 0 < q 0) (hη : q 1 ∈ Ioo (-1 : ℝ) 1)
    (hu : ContDiffAt ℝ 2 u (oblateSpheroidalCoordinates c q)) :
    let U := u ∘ oblateSpheroidalCoordinates c
    laplacian u (oblateSpheroidalCoordinates c q) =
      (((1 + (q 0) ^ 2 : ℝ) * coordinateDeriv [0, 0] U q +
          (2 * q 0 : ℝ) * coordinateDeriv [0] U q +
          (1 - (q 1) ^ 2 : ℝ) * coordinateDeriv [1, 1] U q -
          (2 * q 1 : ℝ) * coordinateDeriv [1] U q) +
        (((q 0) ^ 2 + (q 1) ^ 2) / ((1 + (q 0) ^ 2) * (1 - (q 1) ^ 2)) : ℝ) *
          coordinateDeriv [2, 2] U q) / (c ^ 2 * ((q 0) ^ 2 + (q 1) ^ 2) : ℝ) := by
  intro U
  have hξ2 : 0 < 1 + 1 * q 0 ^ 2 := by positivity
  have hη2 : 0 < 1 + -1 * q 1 ^ 2 := by nlinarith [hη.1, hη.2]
  set P := Real.sqrt (1 + 1 * q 0 ^ 2) with hP
  set R := Real.sqrt (1 + -1 * q 1 ^ 2) with hR
  have hP0 : 0 < P := Real.sqrt_pos.2 hξ2
  have hR0 : 0 < R := Real.sqrt_pos.2 hη2
  have hP2 : P ^ 2 = 1 + 1 * q 0 ^ 2 := Real.sq_sqrt hξ2.le
  have hR2 : R ^ 2 = 1 + -1 * q 1 ^ 2 := Real.sq_sqrt hη2.le
  have hW : ∀ x y : ℝ, Real.sqrt ((1 + x ^ 2) * (1 - y ^ 2)) =
      Real.sqrt (1 + 1 * x ^ 2) * Real.sqrt (1 + -1 * y ^ 2) := fun x y => by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have hφ : ContDiffAt ℝ 2 (oblateSpheroidalCoordinates c) q := by
    have hc0 := contDiff_apply_coord (n := 3) 0 (m := 2)
    have hc1 := contDiff_apply_coord (n := 3) 1 (m := 2)
    have hc2 := contDiff_apply_coord (n := 3) 2 (m := 2)
    have hS : ContDiffAt ℝ 2
        (fun p : EuclideanSpace ℝ (Fin 3) => Real.sqrt ((1 + p 0 ^ 2) * (1 - p 1 ^ 2))) q :=
      ((contDiff_const.add (hc0.pow 2)).mul (contDiff_const.sub (hc1.pow 2))).contDiffAt.sqrt
        (by nlinarith [hη.1, hη.2])
    unfold oblateSpheroidalCoordinates
    exact contDiffAt_toLp_three ((contDiffAt_const.mul hS).mul hc2.cos.contDiffAt)
      ((contDiffAt_const.mul hS).mul hc2.sin.contDiffAt)
      ((contDiffAt_const.mul hc0.contDiffAt).mul hc1.contDiffAt)
  obtain ⟨ha0, hb0⟩ := coordinateDeriv_of_hasDerivAt_line 0 hφ
    (γ' := fun t => WithLp.toLp 2 ![c * (1 * t / Real.sqrt (1 + 1 * t ^ 2) * R) * Real.cos (q 2),
      c * (1 * t / Real.sqrt (1 + 1 * t ^ 2) * R) * Real.sin (q 2), c * 1 * q 1])
    (v := WithLp.toLp 2 ![c * (1 * 1 / ((1 + 1 * q 0 ^ 2) * P) * R) * Real.cos (q 2),
      c * (1 * 1 / ((1 + 1 * q 0 ^ 2) * P) * R) * Real.sin (q 2), 0])
    (Eventually.of_forall fun t => by
      have : oblateSpheroidalCoordinates c ∘ sepCoordinateLine q 0 = fun s => WithLp.toLp 2
          ![c * (Real.sqrt (1 + 1 * s ^ 2) * R) * Real.cos (q 2),
            c * (Real.sqrt (1 + 1 * s ^ 2) * R) * Real.sin (q 2), c * s * q 1] := by
        funext s; simp [oblateSpheroidalCoordinates_def, sepCoordinateLine_apply, hW, hR]
      rw [this]
      exact hasDerivAt_toLp_three
        (((hasDerivAt_sqrt_quadratic 1 1 t (by positivity)).mul_const R).const_mul c |>.mul_const _)
        (((hasDerivAt_sqrt_quadratic 1 1 t (by positivity)).mul_const R).const_mul c |>.mul_const _)
        (((hasDerivAt_id t).const_mul c).mul_const _))
    (hasDerivAt_toLp_three
      (((hasDerivAt_mul_div_sqrt_quadratic 1 1 _ hξ2).mul_const R).const_mul c |>.mul_const _)
      (((hasDerivAt_mul_div_sqrt_quadratic 1 1 _ hξ2).mul_const R).const_mul c |>.mul_const _)
      (hasDerivAt_const _ _))
  obtain ⟨ha1, hb1⟩ := coordinateDeriv_of_hasDerivAt_line 1 hφ
    (γ' := fun t => WithLp.toLp 2
      ![c * (P * (-1 * t / Real.sqrt (1 + -1 * t ^ 2))) * Real.cos (q 2),
        c * (P * (-1 * t / Real.sqrt (1 + -1 * t ^ 2))) * Real.sin (q 2), c * q 0 * 1])
    (v := WithLp.toLp 2 ![c * (P * (1 * -1 / ((1 + -1 * q 1 ^ 2) * R))) * Real.cos (q 2),
      c * (P * (1 * -1 / ((1 + -1 * q 1 ^ 2) * R))) * Real.sin (q 2), 0])
    (by
      have hopen : IsOpen {t : ℝ | 0 < 1 + -1 * t ^ 2} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hη2] with t ht
      have : oblateSpheroidalCoordinates c ∘ sepCoordinateLine q 1 = fun s => WithLp.toLp 2
          ![c * (P * Real.sqrt (1 + -1 * s ^ 2)) * Real.cos (q 2),
            c * (P * Real.sqrt (1 + -1 * s ^ 2)) * Real.sin (q 2), c * q 0 * s] := by
        funext s; simp [oblateSpheroidalCoordinates_def, sepCoordinateLine_apply, hW, hP]
      rw [this]
      exact hasDerivAt_toLp_three
        (((hasDerivAt_sqrt_quadratic 1 (-1) t ht).const_mul P).const_mul c |>.mul_const _)
        (((hasDerivAt_sqrt_quadratic 1 (-1) t ht).const_mul P).const_mul c |>.mul_const _)
        ((hasDerivAt_id t).const_mul _))
    (hasDerivAt_toLp_three
      (((hasDerivAt_mul_div_sqrt_quadratic 1 (-1) _ hη2).const_mul P).const_mul c |>.mul_const _)
      (((hasDerivAt_mul_div_sqrt_quadratic 1 (-1) _ hη2).const_mul P).const_mul c |>.mul_const _)
      (hasDerivAt_const _ _))
  obtain ⟨ha2, hb2⟩ := coordinateDeriv_of_hasDerivAt_line 2 hφ
    (γ' := fun t => WithLp.toLp 2 ![c * (P * R) * -Real.sin t, c * (P * R) * Real.cos t, 0])
    (v := WithLp.toLp 2 ![c * (P * R) * -Real.cos (q 2), c * (P * R) * -Real.sin (q 2), 0])
    (Eventually.of_forall fun t => by
      have : oblateSpheroidalCoordinates c ∘ sepCoordinateLine q 2 = fun s => WithLp.toLp 2
          ![c * (P * R) * Real.cos s, c * (P * R) * Real.sin s, c * q 0 * q 1] := by
        funext s; simp [oblateSpheroidalCoordinates_def, sepCoordinateLine_apply, hW, hP, hR]
      rw [this]
      exact hasDerivAt_toLp_three ((Real.hasDerivAt_cos t).const_mul _)
        ((Real.hasDerivAt_sin t).const_mul _) (hasDerivAt_const _ _))
    (hasDerivAt_toLp_three ((Real.hasDerivAt_sin _).neg.const_mul _)
      ((Real.hasDerivAt_cos _).const_mul _) (hasDerivAt_const _ _))
  beta_reduce at ha0 ha1
  rw [← hP] at ha0
  rw [← hR] at ha1
  have hc0 := hc.ne'
  have hq2 : 0 < q 0 ^ 2 + q 1 ^ 2 := by positivity
  have hq2' := hq2.ne'
  have hξ2' := hξ2.ne'
  have hη2'' : 1 - q 1 ^ 2 ≠ 0 := by linarith
  have hP0' := hP0.ne'
  have hR0' := hR0.ne'
  have key := laplacian_eq_sum_of_orthogonal_chart hu hφ
    ![c ^ 2 * (q 0 ^ 2 + q 1 ^ 2) / (1 + 1 * q 0 ^ 2),
      c ^ 2 * (q 0 ^ 2 + q 1 ^ 2) / (1 + -1 * q 1 ^ 2),
      c ^ 2 * ((1 + 1 * q 0 ^ 2) * (1 + -1 * q 1 ^ 2))]
    (fun i => by
      fin_cases i
      · exact div_pos (mul_pos (pow_pos hc 2) hq2) hξ2
      · exact div_pos (mul_pos (pow_pos hc 2) hq2) hη2
      · exact mul_pos (pow_pos hc 2) (mul_pos hξ2 hη2))
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp only [ha0, ha1, ha2, inner_toLp_three] <;> norm_num <;> field_simp <;>
        ring_nf <;> simp only [hP2, hR2, Real.cos_sq'] <;> field_simp <;> ring_nf)
    ![![q 0 * (1 + -1 * q 1 ^ 2) / ((1 + 1 * q 0 ^ 2) * (q 0 ^ 2 + q 1 ^ 2)),
        -(q 1 * (1 + -1 * q 1 ^ 2)) / ((1 + 1 * q 0 ^ 2) * (q 0 ^ 2 + q 1 ^ 2)), 0],
      ![-(q 0 * (1 + 1 * q 0 ^ 2)) / ((1 + -1 * q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2)),
        q 1 * (1 + 1 * q 0 ^ 2) / ((1 + -1 * q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2)), 0],
      ![-(q 0 * (1 + -1 * q 1 ^ 2) * (1 + 1 * q 0 ^ 2)) / (q 0 ^ 2 + q 1 ^ 2),
        q 1 * (1 + 1 * q 0 ^ 2) * (1 + -1 * q 1 ^ 2) / (q 0 ^ 2 + q 1 ^ 2), 0]]
    (fun k => by
      fin_cases k <;> ext i <;> fin_cases i <;>
        simp [ha0, ha1, ha2, hb0, hb1, hb2, Fin.sum_univ_three] <;> field_simp <;>
        ring_nf <;> simp only [hP2, hR2] <;> ring_nf)
  rw [key]
  simp [Fin.sum_univ_three, Complex.real_smul]
  have h1 : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  have h2 : (q 0 : ℂ) ^ 2 + (q 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hq2'
  have h3 : 1 + (q 0 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by simpa using hξ2')
  have h4 : 1 - (q 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hη2''
  have h5 : 1 + -(q 1 : ℂ) ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
  field_simp
  ring

end EuclideanSpace
