/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Logic.Function.Extend
import TauCeti.MeasureTheory.Integral.Circle.ContinuousMap
import TauCeti.Topology.ContinuousOn.Extension

/-!
# The closed disk algebra

`Complex.closedDiskAlgebra c R` is the Banach algebra of continuous functions on the closed
disk of center `c` and radius `R` that are holomorphic in its interior. The divided slope
at an interior point splits a function into its value and a multiple of the coordinate
minus that point. Analytic families can be restricted to the disk algebra and evaluated
jointly in the parameter and the disk variable.

The construction and the analytic family lemmas follow TauCeti's disk algebra.
-/

public section

namespace Complex

open TauCeti Filter Metric Set Topology

/-- The disc algebra `A(closedBall c R)` of continuous functions on `closedBall c R` that are
holomorphic on `ball c R`, as a complex subalgebra of `C(closedBall c R, ℂ)` with the supremum
norm. -/
noncomputable def closedDiskAlgebra (c : ℂ) (R : ℝ) : Subalgebra ℂ C(closedBall c R, ℂ) :=
  (holomorphicFunctions ⟨ball c R, isOpen_ball⟩).comap
    (ContinuousMap.compRightAlgHom ℂ ℂ (ContinuousMap.inclusion ball_subset_closedBall))

/-- A continuous function on `closedBall c R` belongs to `closedDiskAlgebra c R` if and only if its
restriction to `ball c R` belongs to `holomorphicFunctions ⟨ball c R, isOpen_ball⟩`. -/
theorem mem_closedDiskAlgebra_iff_comp_inclusion {c : ℂ} {R : ℝ} {f : C(closedBall c R, ℂ)} :
    f ∈ closedDiskAlgebra c R ↔
      f.comp (ContinuousMap.inclusion ball_subset_closedBall) ∈
        holomorphicFunctions ⟨ball c R, isOpen_ball⟩ := by
  rw [closedDiskAlgebra, Subalgebra.mem_comap, ContinuousMap.compRightAlgHom_apply]

/-- Holomorphy on `ball c R` can be tested on any ambient function agreeing with `f` on
`closedBall c R`. -/
theorem mem_closedDiskAlgebra_iff_of_eqOn {c : ℂ} {R : ℝ} {f : C(closedBall c R, ℂ)} {g : ℂ → ℂ}
    (hgf : ∀ z : closedBall c R, g z = f z) :
    f ∈ closedDiskAlgebra c R ↔ DifferentiableOn ℂ g (ball c R) := by
  rw [mem_closedDiskAlgebra_iff_comp_inclusion]
  exact mem_holomorphicFunctions_iff_of_eqOn fun z =>
    hgf ⟨z.val, ball_subset_closedBall z.property⟩

/-- Equivalently, the extension by zero outside `closedBall c R` is holomorphic on `ball c R`. -/
theorem mem_closedDiskAlgebra_iff_extend {c : ℂ} {R : ℝ} {f : C(closedBall c R, ℂ)} :
    f ∈ closedDiskAlgebra c R ↔
      DifferentiableOn ℂ (Function.extend Subtype.val f (fun _ => 0)) (ball c R) :=
  mem_closedDiskAlgebra_iff_of_eqOn fun z => Subtype.val_injective.extend_apply f (fun _ => 0) z

/-- The disc algebra is a closed subalgebra of `C(closedBall c R, ℂ)`: it is the preimage of the
closed subalgebra of holomorphic functions on `ball c R` under continuous restriction. -/
theorem isClosed_closedDiskAlgebra (c : ℂ) (R : ℝ) :
    IsClosed (closedDiskAlgebra c R : Set C(closedBall c R, ℂ)) :=
  (isClosed_holomorphicFunctions ⟨ball c R, isOpen_ball⟩).preimage
    (ContinuousMap.compRightAlgHom_continuous ℂ ℂ
      (ContinuousMap.inclusion ball_subset_closedBall))

/-- The disc algebra is a Banach algebra with the supremum norm. -/
instance (c : ℂ) (R : ℝ) : CompleteSpace (closedDiskAlgebra c R) :=
  (isClosed_closedDiskAlgebra c R).completeSpace_coe

namespace ClosedDiskAlgebra

variable {c : ℂ} {R : ℝ}

/-- Construct an element of `closedDiskAlgebra c R` from an ambient function continuous on
`closedBall c R` and holomorphic on `ball c R`. -/
def of (c : ℂ) (R : ℝ) (g : ℂ → ℂ) (hc : ContinuousOn g (closedBall c R))
    (hd : DifferentiableOn ℂ g (ball c R)) : closedDiskAlgebra c R :=
  ⟨⟨fun z => g z, hc.domRestrict⟩,
    (mem_closedDiskAlgebra_iff_of_eqOn (f := ⟨fun z => g z, hc.domRestrict⟩) fun _ => rfl).2 hd⟩

/-- Evaluating `of c R g hc hd` at `z : closedBall c R` returns `g z`. -/
@[simp]
theorem of_apply (g : ℂ → ℂ) (hc : ContinuousOn g (closedBall c R))
    (hd : DifferentiableOn ℂ g (ball c R)) (z : closedBall c R) :
    (of c R g hc hd : C(closedBall c R, ℂ)) z = g z := (rfl)

/-- The canonical ambient representative obtained by extending by zero outside `closedBall c R`. -/
noncomputable def extend (f : closedDiskAlgebra c R) : ℂ → ℂ :=
  Function.extend Subtype.val (f : C(closedBall c R, ℂ)) (fun _ => 0)

/-- On `closedBall c R`, the zero extension agrees with `f`. -/
@[simp]
theorem extend_apply (f : closedDiskAlgebra c R) (z : closedBall c R) :
    extend f z = (f : C(closedBall c R, ℂ)) z :=
  Subtype.val_injective.extend_apply _ _ _

/-- On `closedBall c R`, the zero extension of `of c R g hc hd` agrees with `g`. -/
@[simp]
theorem extend_of (g : ℂ → ℂ) (hc : ContinuousOn g (closedBall c R))
    (hd : DifferentiableOn ℂ g (ball c R)) {z : ℂ} (hz : z ∈ closedBall c R) :
    extend (of c R g hc hd) z = g z :=
  extend_apply (of c R g hc hd) ⟨z, hz⟩

/-- Zero extension sends `0` to `0`. -/
@[simp]
theorem extend_zero : extend (0 : closedDiskAlgebra c R) = 0 := by
  simp [extend, ← Pi.zero_def]

/-- Zero extension commutes with addition. -/
@[simp]
theorem extend_add (f g : closedDiskAlgebra c R) : extend (f + g) = extend f + extend g := by
  simpa [extend, ← Pi.zero_def] using
    Function.extend_add Subtype.val (f : C(closedBall c R, ℂ)) g 0 0

/-- Zero extension commutes with complex scalar multiplication. -/
@[simp]
theorem extend_smul (a : ℂ) (f : closedDiskAlgebra c R) : extend (a • f) = a • extend f := by
  simpa [extend, ← Pi.zero_def] using
    Function.extend_smul a Subtype.val (f : C(closedBall c R, ℂ)) 0

/-- The zero extension is continuous on `closedBall c R`. -/
theorem continuousOn_extend (f : closedDiskAlgebra c R) :
    ContinuousOn (extend f) (closedBall c R) :=
  (f : C(closedBall c R, ℂ)).continuous.continuousOn_extend_subtypeVal _

/-- The zero extension is holomorphic on `ball c R`. -/
theorem differentiableOn_extend (f : closedDiskAlgebra c R) :
    DifferentiableOn ℂ (extend f) (ball c R) :=
  mem_closedDiskAlgebra_iff_extend.mp f.property

/-- The coordinate element `z ↦ z` in `closedDiskAlgebra c R`. -/
def coordinate (c : ℂ) (R : ℝ) : closedDiskAlgebra c R :=
  of c R id continuousOn_id differentiableOn_id

/-- Evaluating the coordinate element `coordinate c R` at `z` returns `z`. -/
@[simp]
theorem coordinate_apply (c : ℂ) (R : ℝ) (z : closedBall c R) :
    (coordinate c R : C(closedBall c R, ℂ)) z = z := (rfl)

/-- On `closedBall c R`, the zero extension of `coordinate c R` is the identity. -/
@[simp]
theorem extend_coordinate {z : ℂ} (hz : z ∈ closedBall c R) :
    extend (coordinate c R) z = z :=
  extend_of id continuousOn_id differentiableOn_id hz

/-- Divided-difference element `_root_.dslope (extend f) a` in `closedDiskAlgebra c R`. -/
private noncomputable def dslopeFunction {a : ℂ} (ha : a ∈ ball c R) (f : closedDiskAlgebra c R) :
    closedDiskAlgebra c R :=
  of c R (_root_.dslope (extend f) a)
    ((continuousOn_dslope (closedBall_mem_nhds_of_mem ha)).2
      ⟨continuousOn_extend f,
        (differentiableOn_extend f).differentiableAt (isOpen_ball.mem_nhds ha)⟩)
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).2 (differentiableOn_extend f))

private theorem dslopeFunction_apply {a : ℂ} (ha : a ∈ ball c R) (f : closedDiskAlgebra c R)
    (z : closedBall c R) :
    (dslopeFunction ha f : C(closedBall c R, ℂ)) z = _root_.dslope (extend f) a z := (rfl)

private theorem coordinate_sub_algebraMap_mul_dslopeFunction_add {a : ℂ} (ha : a ∈ ball c R)
    (f : closedDiskAlgebra c R) :
    (coordinate c R - algebraMap ℂ (closedDiskAlgebra c R) a) * dslopeFunction ha f +
      algebraMap ℂ (closedDiskAlgebra c R) (extend f a) = f := by
  apply Subtype.ext
  ext z
  have h := sub_smul_dslope (extend f) a z.val
  rw [smul_eq_mul, extend_apply f z] at h
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_sub,
    Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, Subalgebra.coe_one,
    ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one,
    coordinate_apply, dslopeFunction_apply]
  linear_combination h

private theorem eq_dslopeFunction_and_eq_of_coordinate_sub_algebraMap_mul_add {a : ℂ}
    (ha : a ∈ ball c R)
    {f q : closedDiskAlgebra c R} {c₀ : ℂ}
    (h : (coordinate c R - algebraMap ℂ (closedDiskAlgebra c R) a) * q +
      algebraMap ℂ (closedDiskAlgebra c R) c₀ = f) :
    q = dslopeFunction ha f ∧ c₀ = extend f a := by
  have heval (z : closedBall c R) :
      (z.val - a) * (q : C(closedBall c R, ℂ)) z + c₀ = (f : C(closedBall c R, ℂ)) z := by
    have hz := congrArg (fun g : closedDiskAlgebra c R => (g : C(closedBall c R, ℂ)) z) h
    simpa [Algebra.algebraMap_eq_smul_one, mul_one] using hz
  have hc₀ : c₀ = extend f a := by
    have h0 := heval ⟨a, ball_subset_closedBall ha⟩
    simpa [extend_apply f ⟨a, ball_subset_closedBall ha⟩] using h0
  have hne : ∀ z : closedBall c R, z.val ≠ a →
      (q : C(closedBall c R, ℂ)) z = (dslopeFunction ha f : C(closedBall c R, ℂ)) z := by
    intro z hza
    rw [dslopeFunction_apply, dslope_of_ne _ hza, slope_def_module, smul_eq_mul, extend_apply f z]
    have hz := heval z
    rw [hc₀] at hz
    rw [eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.2 hza)]
    linear_combination hz
  have hev : extend q =ᶠ[𝓝[≠] a] extend (dslopeFunction ha f) := by
    filter_upwards [inter_mem_nhdsWithin _ (closedBall_mem_nhds_of_mem ha)] with w ⟨hw_ne, hw_cb⟩
    rw [extend_apply q ⟨w, hw_cb⟩, extend_apply (dslopeFunction ha f) ⟨w, hw_cb⟩]
    exact hne ⟨w, hw_cb⟩ hw_ne
  have hqc : ContinuousAt (extend q) a :=
    (continuousOn_extend q).continuousAt (closedBall_mem_nhds_of_mem ha)
  have hfc : ContinuousAt (extend (dslopeFunction ha f)) a :=
    (continuousOn_extend (dslopeFunction ha f)).continuousAt (closedBall_mem_nhds_of_mem ha)
  have ha_eq : extend q a = extend (dslopeFunction ha f) a :=
    (((hqc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hfc).1 hev)).self_of_nhds
  refine ⟨?_, hc₀⟩
  apply Subtype.ext
  ext z
  by_cases hza : z.val = a
  · have hz_eq : z = ⟨a, ball_subset_closedBall ha⟩ := Subtype.ext hza
    subst hz_eq
    rw [← extend_apply q ⟨a, ball_subset_closedBall ha⟩,
      ← extend_apply (dslopeFunction ha f) ⟨a, ball_subset_closedBall ha⟩, ha_eq]
  · exact hne z hza

/-- Underlying linear map for `DiscAlgebra.dslope`. -/
private noncomputable def dslopeLinear {a : ℂ} (ha : a ∈ ball c R) :
    closedDiskAlgebra c R →ₗ[ℂ] closedDiskAlgebra c R where
  toFun := dslopeFunction ha
  map_add' f g := by
    refine (eq_dslopeFunction_and_eq_of_coordinate_sub_algebraMap_mul_add ha
      (f := f + g) (c₀ := extend (f + g) a) ?_).1.symm
    rw [extend_add, Pi.add_apply, map_add]
    linear_combination coordinate_sub_algebraMap_mul_dslopeFunction_add ha f +
      coordinate_sub_algebraMap_mul_dslopeFunction_add ha g
  map_smul' k f := by
    refine (eq_dslopeFunction_and_eq_of_coordinate_sub_algebraMap_mul_add ha
      (f := k • f) (c₀ := extend (k • f) a) ?_).1.symm
    rw [extend_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    simp only [RingHom.id_apply, Algebra.smul_def]
    linear_combination
      algebraMap ℂ (closedDiskAlgebra c R) k * coordinate_sub_algebraMap_mul_dslopeFunction_add ha f

/-- The divided-difference operator `f ↦ (z ↦ (f z - f a) / (z - a))` (with value `f'(a)` at
`a`) at an interior point `a ∈ ball c R`, as a bounded `ℂ`-linear endomorphism of
`closedDiskAlgebra c R`. -/
noncomputable def dslope {a : ℂ} (ha : a ∈ ball c R) :
    closedDiskAlgebra c R →L[ℂ] closedDiskAlgebra c R :=
  ContinuousLinearMap.ofIsClosedGraph (g := dslopeLinear ha) <| by
    have hgraph : ((dslopeLinear ha).graph : Set (closedDiskAlgebra c R × closedDiskAlgebra c R)) =
        {p : closedDiskAlgebra c R × closedDiskAlgebra c R |
          (coordinate c R - algebraMap ℂ (closedDiskAlgebra c R) a) * p.2 +
            algebraMap ℂ (closedDiskAlgebra c R)
              ((p.1 : C(closedBall c R, ℂ)) ⟨a, ball_subset_closedBall ha⟩) = p.1} := by
      ext ⟨f, q⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq,
        ← extend_apply f ⟨a, ball_subset_closedBall ha⟩]
      exact ⟨fun h => h ▸ coordinate_sub_algebraMap_mul_dslopeFunction_add ha f,
        fun h => (eq_dslopeFunction_and_eq_of_coordinate_sub_algebraMap_mul_add ha h).1⟩
    rw [hgraph]
    refine isClosed_eq ?_ continuous_fst
    exact (continuous_const.mul continuous_snd).add
      ((algebraMapCLM ℂ (closedDiskAlgebra c R)).continuous.comp
        ((continuous_eval_const (⟨a, ball_subset_closedBall ha⟩ : closedBall c R)).comp
          (continuous_subtype_val.comp continuous_fst)))

private theorem dslope_eq_dslopeLinear {a : ℂ} (ha : a ∈ ball c R) (f : closedDiskAlgebra c R) :
    dslope ha f = dslopeLinear ha f :=
  congrFun (ContinuousLinearMap.coeFn_ofIsClosedGraph _) f

/-- Dividing off the value at an interior point `a ∈ ball c R` recovers `f`:
`(coordinate c R - a) * dslope ha f + f(a) = f`. -/
@[simp]
theorem coordinate_sub_algebraMap_mul_dslope_add {a : ℂ} (ha : a ∈ ball c R)
    (f : closedDiskAlgebra c R) :
    (coordinate c R - algebraMap ℂ (closedDiskAlgebra c R) a) * dslope ha f +
      algebraMap ℂ (closedDiskAlgebra c R) (extend f a) = f := by
  rw [dslope_eq_dslopeLinear]
  exact coordinate_sub_algebraMap_mul_dslopeFunction_add ha f

/-- Division with remainder by `coordinate c R - a` in `closedDiskAlgebra c R`:
`(coordinate c R - a) * q + c₀ = f` holds if and only if `q = dslope ha f` and `c₀ = extend f a`. -/
theorem coordinate_sub_algebraMap_mul_add_eq_iff {a : ℂ} (ha : a ∈ ball c R)
    {f q : closedDiskAlgebra c R} {c₀ : ℂ} :
    (coordinate c R - algebraMap ℂ (closedDiskAlgebra c R) a) * q +
        algebraMap ℂ (closedDiskAlgebra c R) c₀ = f ↔
      q = dslope ha f ∧ c₀ = extend f a := by
  rw [dslope_eq_dslopeLinear]
  exact ⟨eq_dslopeFunction_and_eq_of_coordinate_sub_algebraMap_mul_add ha, by
    rintro ⟨rfl, rfl⟩
    exact coordinate_sub_algebraMap_mul_dslopeFunction_add ha f⟩

/-- Construct an element of `closedDiskAlgebra c R` from an ambient function `g : ℂ → ℂ`. Return a
default element `d` if `g` is not continuous on `closedBall c R` and holomorphic on `ball c R`. -/
noncomputable def ofFunctionOrDefault (c : ℂ) (R : ℝ) (g : ℂ → ℂ)
    (d : closedDiskAlgebra c R) : closedDiskAlgebra c R :=
  open Classical in
  if h : ContinuousOn g (closedBall c R) ∧ DifferentiableOn ℂ g (ball c R) then
    of c R g h.1 h.2
  else d

/-- If `g` is continuous on the closed disk and holomorphic in its interior,
`ofFunctionOrDefault c R g d` agrees
with `of c R g`. -/
@[simp]
theorem ofFunctionOrDefault_of_continuousOn_differentiableOn {g : ℂ → ℂ} {d : closedDiskAlgebra c R}
    (hc : ContinuousOn g (closedBall c R)) (hd : DifferentiableOn ℂ g (ball c R)) :
    ofFunctionOrDefault c R g d = of c R g hc hd := by
  dsimp only [ofFunctionOrDefault]
  exact dite_eq_left ⟨hc, hd⟩

/-- Evaluation of `ofFunctionOrDefault c R g d` when `g` is continuous on the closed disk and
holomorphic on
`ball c R`. -/
theorem ofFunctionOrDefault_apply_of_continuousOn_differentiableOn
    {g : ℂ → ℂ} {d : closedDiskAlgebra c R}
    (hc : ContinuousOn g (closedBall c R)) (hd : DifferentiableOn ℂ g (ball c R))
    (z : closedBall c R) :
    (ofFunctionOrDefault c R g d : C(closedBall c R, ℂ)) z = g z := by
  rw [ofFunctionOrDefault_of_continuousOn_differentiableOn hc hd, of_apply]

/-- Evaluation of `ofFunctionOrDefault c R g d` when `g` is analytic on `closedBall c R`. -/
theorem ofFunctionOrDefault_apply_of_analyticOnNhd {g : ℂ → ℂ} {d : closedDiskAlgebra c R}
    (hg : AnalyticOnNhd ℂ g (closedBall c R)) (z : closedBall c R) :
    (ofFunctionOrDefault c R g d : C(closedBall c R, ℂ)) z = g z :=
  ofFunctionOrDefault_apply_of_continuousOn_differentiableOn hg.continuousOn
    (hg.mono ball_subset_closedBall).differentiableOn z

private theorem differentiableAt_submodule_of_coe {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S : Submodule ℂ F} {f : E → S} {a : E} (hS : IsClosed (S : Set F))
    (hg : DifferentiableAt ℂ (fun x ↦ (f x : F)) a) : DifferentiableAt ℂ f a := by
  have hfg := hg.hasFDerivAt
  have hmem : ∀ v, fderiv ℂ (fun x ↦ (f x : F)) a v ∈ S :=
    hfg.apply_mem_of_eventually_sub_mem hS
      (Eventually.of_forall fun y ↦ S.sub_mem (f y).property (f a).property)
  let L : E →L[ℂ] S := (fderiv ℂ (fun x ↦ (f x : F)) a).codRestrict S hmem
  exact (HasFDerivAt.of_comp_of_isEmbedding (f := S.subtypeL) (f' := S.subtypeL) (g := f) (g' := L)
    (Topology.IsEmbedding.subtypeVal.continuousAt_iff.2 hg.continuousAt)
    S.subtypeL.hasFDerivAt Topology.IsEmbedding.subtypeVal hfg EventuallyEq.rfl).differentiableAt

/-- A jointly analytic family `F : E × ℂ → ℂ` on `{a} × closedBall c R`, with `E`
finite-dimensional over `ℂ`, induces an analytic map
`x ↦ ofFunctionOrDefault c R (fun z => F (x, z)) d` into
`closedDiskAlgebra c R` at `a`. -/
theorem analyticAt_ofFunctionOrDefault_of_analyticAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} {a : E} {d : closedDiskAlgebra c R}
    (hF : ∀ z ∈ closedBall c R, AnalyticAt ℂ F (a, z)) :
    AnalyticAt ℂ (fun x => ofFunctionOrDefault c R (fun z => F (x, z)) d) a := by
  let g : E → C(closedBall c R, ℂ) := fun x => ContinuousMap.mkD (fun z => F (x, z.val)) 0
  have hg : AnalyticAt ℂ g a :=
    TauCeti.analyticAt_mkD_of_analyticAt (K := closedBall c R) continuous_subtype_val
      fun z => hF z.val z.property
  have hnear : ∀ᶠ x in 𝓝 a, ∀ z ∈ closedBall c R, AnalyticAt ℂ F (x, z) :=
    (isCompact_closedBall c R).eventually_forall_of_forall_eventually fun z hz =>
      (hF z hz).eventually_analyticAt
  obtain ⟨U, hU, hopen, haU⟩ := _root_.eventually_nhds_iff.1 (hnear.and hg.eventually_analyticAt)
  have hcoe (x : E) (hx : x ∈ U) :
      (ofFunctionOrDefault c R (fun z => F (x, z)) d : C(closedBall c R, ℂ)) = g x := by
    have han : AnalyticOnNhd ℂ (fun z => F (x, z)) (closedBall c R) :=
      fun z hz => ((hU x hx).1 z hz).curry_right
    ext z
    dsimp only [g]
    rw [ofFunctionOrDefault_apply_of_analyticOnNhd han,
      ContinuousMap.mkD_apply_of_continuous (f := fun z : closedBall c R => F (x, z.val))
        (han.continuousOn.comp_continuous continuous_subtype_val fun w => w.property)]
  refine DifferentiableOn.analyticAt_of_finiteDimensional (s := U) (fun x hx => ?_)
    (hopen.mem_nhds haU)
  refine (differentiableAt_submodule_of_coe (S := (closedDiskAlgebra c R).toSubmodule)
    (isClosed_closedDiskAlgebra c R) ?_).differentiableWithinAt
  exact (hU x hx).2.differentiableAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => hcoe y hy)

/-- An analytic map `W : E → closedDiskAlgebra c R` on a complex normed space `E` evaluates to
a jointly analytic function `(x, z) ↦ extend (W x) z` at every `(a, z₀)` with `z₀ ∈ ball c R`. -/
theorem analyticAt_extend_of_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : E → closedDiskAlgebra c R} {a : E} {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball c R) (hW : AnalyticAt ℂ W a) :
    AnalyticAt ℂ (fun q : E × ℂ => extend (W q.1) q.2) (a, z₀) := by
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.1 hz₀)
  have hsphere_sub : sphere c |R| ⊆ closedBall c R := by
    rw [abs_of_pos hR]
    exact sphere_subset_closedBall
  let res : closedDiskAlgebra c R →L[ℂ] C(sphere c |R|, ℂ) :=
    (ContinuousMap.compCLM ℂ ℂ (ContinuousMap.inclusion hsphere_sub)).comp
      (closedDiskAlgebra c R).valA.toContinuousLinearMap
  -- The Cauchy kernel `z ↦ (ζ ↦ (ζ - z)⁻¹)` as a `C(sphere c |R|, ℂ)`-valued analytic map near
  -- `z₀`.
  let ker : ℂ → C(sphere c |R|, ℂ) :=
    fun z => ContinuousMap.mkD (fun ζ : sphere c |R| => (ζ.val - z)⁻¹) 0
  have hne {z : ℂ} (hz : z ∈ ball c R) (ζ : sphere c |R|) : ζ.val - z ≠ 0 := by
    refine sub_ne_zero.2 fun h => (mem_ball.1 hz).ne ?_
    rw [← h, mem_sphere.1 ζ.property, abs_of_pos hR]
  have hker : AnalyticAt ℂ ker z₀ :=
    TauCeti.analyticAt_mkD_of_analyticAt continuous_subtype_val fun ζ =>
      (analyticAt_snd.sub analyticAt_fst).inv (hne hz₀ ζ)
  -- Represent `extend (W x) z` on `E × ball c R` via Cauchy's integral formula.
  let Φ : E × ℂ → ℂ := fun q =>
    (2 * Real.pi * I : ℂ)⁻¹ * circleIntegralCLM c R (ker q.2 * res (W q.1))
  have hprod : AnalyticAt ℂ (fun q : E × ℂ => ker q.2 * res (W q.1)) (a, z₀) :=
    (hker.comp_of_eq analyticAt_snd rfl).fun_mul
      (((res.analyticAt _).comp hW).comp_of_eq analyticAt_fst rfl)
  have hci : AnalyticAt ℂ
      (fun q : E × ℂ => circleIntegralCLM c R (ker q.2 * res (W q.1))) (a, z₀) :=
    ((circleIntegralCLM (E := ℂ) c R).analyticAt _).comp hprod
  have hΦ : AnalyticAt ℂ Φ (a, z₀) := analyticAt_const.fun_mul hci
  refine hΦ.congr ?_
  filter_upwards [prod_mem_nhds univ_mem (isOpen_ball.mem_nhds hz₀)] with q hq
  have hcont : Continuous fun ζ : sphere c |R| => (ζ.val - q.2)⁻¹ :=
    continuous_iff_continuousAt.2 fun ζ =>
      ((continuous_subtype_val.sub continuous_const).continuousAt).inv₀ (hne hq.2 ζ)
  have hint : circleIntegralCLM c R (ker q.2 * res (W q.1)) =
      ∮ ζ in C(c, R), (ζ - q.2)⁻¹ • extend (W q.1) ζ := by
    refine circleIntegralCLM_eq_circleIntegral c R _ _ fun ζ => ?_
    simp [ker, ContinuousMap.mkD_apply_of_continuous hcont, res,
      ← extend_apply (W q.1) (ContinuousMap.inclusion hsphere_sub ζ)]
  have hdiff : DiffContOnCl ℂ (extend (W q.1)) (ball c R) :=
    ⟨differentiableOn_extend (W q.1),
      (continuousOn_extend (W q.1)).mono closure_ball_subset_closedBall⟩
  dsimp only [Φ]
  rw [hint, ← smul_eq_mul, hdiff.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hq.2]

end ClosedDiskAlgebra

end Complex
