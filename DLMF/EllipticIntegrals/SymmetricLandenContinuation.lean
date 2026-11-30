/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.SymmetricLanden

import DLMF.EllipticIntegrals.SymmetricConnection
import DLMF.EllipticIntegrals.SymmetricRCAddition
import DLMF.EllipticIntegrals.SymmetricSpecialCases
import DLMF.EllipticIntegrals.SymmetricSpecialValues
import Carlson.Elliptic.Addition
import Carlson.RPolynomial.GeneratingIdentities
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import ComplexAnalysis.HalfPlane

/-!
# Complex continuation of the Carlson Landen formulas

DLMF 19.22.4 and 19.22.18–21 hold on connected deformations from positive real
data, with explicit conditions on the cuts. `Landen.affine` maps the complex
parameter `0` to the real part of each root and `I` to the target root.
`Landen.IsBranchDomain` specifies the principal-branch conditions for the
square roots and transformed nodes. For the third-kind formulas the
same conditions on the pole root also keep the poles off the integration ray.

## Main results

* `symmetricEllipticRF_RG_sq_landen_of_preconnected`: the first- and second-kind formulas.
* `symmetricEllipticRJ_sq_landen_of_preconnected`: the incomplete third-kind formula.
* `symmetricEllipticRD_sq_landen_of_preconnected`: specialization to the third node.
* `symmetricEllipticRJ_zero_sq_of_preconnected`: the complete third-kind formula.

The proof uses Carlson's joint analytic composition theorem from lean-codes
and the identity principle for analytic functions.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace DLMF.EllipticIntegrals.Landen

/-- The affine deformation from the real part of `z` at `0` to `z` at `I`. Its restriction to
the real axis is real-valued. -/
def affine (z w : ℂ) : ℂ := z.re + (z.im : ℂ) * w

/-- The value of the affine deformation at a complex parameter. -/
theorem affine_apply (z w : ℂ) : affine z w = z.re + (z.im : ℂ) * w := by
  simp only [affine]

/-- The affine deformation reaches its target at `I`. -/
@[simp] theorem affine_apply_I (z : ℂ) : affine z I = z := by
  apply Complex.ext <;> simp [affine]

/-- The branch conditions for the Landen transformation along a complex deformation.
The first three roots are in the right half-plane, and the two radicals and transformed
nodes are in their principal slit planes. The same conditions on the pole root suffice
for the third-kind transformation. -/
structure IsBranchDomain (x y z : ℂ) : Prop where
  /-- The first original root lies in the open right half-plane. -/
  re_pos_left : 0 < x.re
  /-- The second original root lies in the open right half-plane. -/
  re_pos_right : 0 < y.re
  /-- The third original root lies in the open right half-plane. -/
  re_pos_third : 0 < z.re
  /-- The radicand formed using the two sums lies off the principal cut. -/
  add_radicand : (z + x) * (z + y) ∈ slitPlane
  /-- The radicand formed using the two differences lies off the principal cut. -/
  sub_radicand : (z - x) * (z - y) ∈ slitPlane
  /-- The squared node obtained using the plus sign lies off the principal cut. -/
  add_node : quadraticTransformationP 1 x y z ^ 2 ∈ slitPlane
  /-- The squared node obtained using the minus sign lies off the principal cut. -/
  sub_node : quadraticTransformationP (-1) x y z ^ 2 ∈ slitPlane

/-- Either signed squared node is in the principal slit plane. -/
private lemma signed_node {x y z s : ℂ} (h : IsBranchDomain x y z) (hs : s = 1 ∨ s = -1) :
    quadraticTransformationP s x y z ^ 2 ∈ slitPlane := by
  rcases hs with rfl | rfl
  · exact h.add_node
  · exact h.sub_node

/-- Principal radical composition on a compatible branch of the Landen transformation. -/
private lemma analyticAt_quadraticTransformationP {x y z : ℂ → ℂ} {q s : ℂ}
    (hx : AnalyticAt ℂ x q) (hy : AnalyticAt ℂ y q) (hz : AnalyticAt ℂ z q)
    (h : IsBranchDomain (x q) (y q) (z q)) :
    AnalyticAt ℂ (fun w => quadraticTransformationP s (x w) (y w) (z w)) q := by
  have ha : AnalyticAt ℂ (fun w => ((z w + x w) * (z w + y w)) ^ (1 / 2 : ℂ)) q :=
    ((hz.add hx).mul (hz.add hy)).cpow analyticAt_const h.add_radicand
  have hb : AnalyticAt ℂ (fun w => ((z w - x w) * (z w - y w)) ^ (1 / 2 : ℂ)) q :=
    ((hz.sub hx).mul (hz.sub hy)).cpow analyticAt_const h.sub_radicand
  unfold quadraticTransformationP
  exact (ha.add (analyticAt_const.mul hb)).div_const (c := (2 : ℂ))

/-- Analyticity of the symmetric first- and second-kind integrals in three slit-plane nodes. -/
private lemma analyticAt_first_second_kind {x y z : ℂ → ℂ} {q : ℂ}
    (hx : AnalyticAt ℂ x q) (hy : AnalyticAt ℂ y q) (hz : AnalyticAt ℂ z q)
    (hx' : x q ∈ slitPlane) (hy' : y q ∈ slitPlane) (hz' : z q ∈ slitPlane) :
    AnalyticAt ℂ (fun w => symmetricEllipticRF (x w) (y w) (z w)) q ∧
    AnalyticAt ℂ (fun w => symmetricEllipticRG (x w) (y w) (z w)) q := by
  have ha (t : ℂ) : AnalyticAt ℂ (fun w =>
      Carlson.carlsonR t (fun _ : Fin 3 => 1 / 2) ![x w, y w, z w]) q := by
    refine Carlson.analyticAt_carlsonR_comp analyticAt_const analyticAt_const ?_ (by
      intro i
      fin_cases i <;> assumption) ?_
    · apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i <;> assumption
    · intro n hn
      have hre := congrArg Complex.re hn
      simp only [Fin.sum_univ_three, add_re, neg_re, natCast_re,
        Complex.div_ofNat_re, one_re] at hre
      have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [hre, hn']
  have hxe := hx.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hx')
  have hye := hy.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hy')
  have hze := hz.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hz')
  constructor
  · refine (ha (-1 / 2)).congr ?_
    filter_upwards [hxe, hye, hze] with w hwx hwy hwz
    exact (symmetricEllipticRF_eq_carlsonRF hwx hwy hwz).symm
  · refine (ha (1 / 2)).congr ?_
    filter_upwards [hxe, hye, hze] with w hwx hwy hwz
    exact (symmetricEllipticRG_eq_carlsonRG hwx hwy hwz).symm

/-- Analyticity of the third-kind integral in slit-plane nodes and pole. -/
private lemma analyticAt_third_kind {x y z p : ℂ → ℂ} {q : ℂ}
    (hx : AnalyticAt ℂ x q) (hy : AnalyticAt ℂ y q) (hz : AnalyticAt ℂ z q)
    (hp : AnalyticAt ℂ p q) (hx' : x q ∈ slitPlane) (hy' : y q ∈ slitPlane)
    (hz' : z q ∈ slitPlane) (hp' : p q ∈ slitPlane) :
    AnalyticAt ℂ (fun w => symmetricEllipticRJ (x w) (y w) (z w) (p w)) q := by
  have ha : AnalyticAt ℂ (fun w =>
      Carlson.carlsonR (-3 / 2) ![1 / 2, 1 / 2, 1 / 2, 1] ![x w, y w, z w, p w]) q := by
    refine Carlson.analyticAt_carlsonR_comp analyticAt_const analyticAt_const ?_ (by
      intro i
      fin_cases i <;> assumption) ?_
    · apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i <;> assumption
    · intro n hn
      have hre := congrArg Complex.re hn
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        add_re, neg_re, natCast_re,
        Complex.div_ofNat_re, one_re] at hre
      have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [hre, hn']
  refine ha.congr ?_
  have hxe := hx.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hx')
  have hye := hy.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hy')
  have hze := hz.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hz')
  have hpe := hp.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hp')
  filter_upwards [hxe, hye, hze, hpe] with w hwx hwy hwz hwp
  exact (symmetricEllipticRJ_eq_carlsonR hwx hwy hwz hwp).symm

/-- The affine deformation is analytic. -/
private lemma analyticAt_affine (z q : ℂ) : AnalyticAt ℂ (affine z) q :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

/-- Real affine values are positive for real parameters near zero when the base is positive. -/
private lemma eventually_pos_real_affine {z : ℂ} (hz : 0 < z.re) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < z.re + z.im * t := by
  have h : Continuous (fun t : ℝ => z.re + z.im * t) := by fun_prop
  refine h.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds ?_)
  simpa only [mem_Ioi, mul_zero, add_zero] using hz

/-- A real germ suffices to compare two holomorphic functions along a connected deformation. -/
private lemma eq_at_I_of_real_germ {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hU : IsPreconnected U) (h₀ : 0 ∈ U) (hI : I ∈ U)
    (hreal : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f t = g t) : f I = g I := by
  have h : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (x := 0)
      fun _ _ => by simp_all
  exact (hf.eqOn_of_preconnected_of_frequently_eq hg hU h₀
    (h.frequently (eventually_nhdsWithin_of_eventually_nhds hreal).frequently)) hI

/-- The affine deformation on the real axis is the corresponding real affine expression. -/
private lemma affine_apply_ofReal (z : ℂ) (t : ℝ) :
    affine z t = ((z.re + z.im * t : ℝ) : ℂ) := by
  simp only [affine, ofReal_mul, ofReal_add]

/-- The midpoint of the two right-half-plane roots also lies in that half-plane. -/
private lemma mean_sq_mem_slitPlane {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    ((x + y) / 2) ^ 2 ∈ slitPlane := by
  apply Complex.sq_mem_slitPlane_of_re_pos
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, add_re]
  positivity

end DLMF.EllipticIntegrals.Landen

namespace DLMF.EllipticIntegrals

open Landen

/-- DLMF 19.22.18 and 19.22.21 on a connected deformation from real roots.
The deformation (w ↦ `Landen.affine · w`) joins the real input at `0` to the complex
input at `I`. The radicals and transformed squared nodes remain on the prescribed
principal branches throughout the preconnected parameter set. -/
@[dlmf 19.22.E18 "restricted to a connected deformation with explicit branch conditions",
  dlmf 19.22.E21 "restricted to a connected deformation with explicit branch conditions"]
theorem symmetricEllipticRF_RG_sq_landen_of_preconnected {x y z : ℂ} {U : Set ℂ}
    (hU : IsPreconnected U) (h₀ : 0 ∈ U) (hI : I ∈ U)
    (hbranch : ∀ w ∈ U, IsBranchDomain (affine x w) (affine y w) (affine z w)) :
    symmetricEllipticRF (x ^ 2) (y ^ 2) (z ^ 2) =
      symmetricEllipticRF (((x + y) / 2) ^ 2)
        (quadraticTransformationP (-1) x y z ^ 2) (quadraticTransformationP 1 x y z ^ 2) ∧
    2 * symmetricEllipticRG (x ^ 2) (y ^ 2) (z ^ 2) =
      4 * symmetricEllipticRG (((x + y) / 2) ^ 2)
        (quadraticTransformationP (-1) x y z ^ 2) (quadraticTransformationP 1 x y z ^ 2) -
      x * y * symmetricEllipticRF (x ^ 2) (y ^ 2) (z ^ 2) - z := by
  let X := affine x
  let Y := affine y
  let Z := affine z
  let A (w : ℂ) := ((X w + Y w) / 2) ^ 2
  let V (w : ℂ) := quadraticTransformationP (-1) (X w) (Y w) (Z w) ^ 2
  let W (w : ℂ) := quadraticTransformationP 1 (X w) (Y w) (Z w) ^ 2
  let oldF (w : ℂ) := symmetricEllipticRF (X w ^ 2) (Y w ^ 2) (Z w ^ 2)
  let oldG (w : ℂ) := symmetricEllipticRG (X w ^ 2) (Y w ^ 2) (Z w ^ 2)
  let newF (w : ℂ) := symmetricEllipticRF (A w) (V w) (W w)
  let newG (w : ℂ) := symmetricEllipticRG (A w) (V w) (W w)
  have hold (w : ℂ) (hw : w ∈ U) : AnalyticAt ℂ oldF w ∧ AnalyticAt ℂ oldG w := by
    have h := hbranch w hw
    exact analyticAt_first_second_kind ((analyticAt_affine x w).pow 2)
      ((analyticAt_affine y w).pow 2) ((analyticAt_affine z w).pow 2)
      (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_left)
          (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_right)
      (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_third)
  have hnew (w : ℂ) (hw : w ∈ U) : AnalyticAt ℂ newF w ∧ AnalyticAt ℂ newG w := by
    have h := hbranch w hw
    have hx := analyticAt_affine x w
    have hy := analyticAt_affine y w
    have hz := analyticAt_affine z w
    exact analyticAt_first_second_kind (((hx.add hy).div_const (c := (2 : ℂ))).pow 2)
      ((analyticAt_quadraticTransformationP hx hy hz h).pow 2)
      ((analyticAt_quadraticTransformationP hx hy hz h).pow 2)
      (mean_sq_mem_slitPlane h.re_pos_left h.re_pos_right) h.sub_node h.add_node
  have hb := hbranch 0 h₀
  have hx : 0 < x.re := by simpa [affine] using hb.re_pos_left
  have hy : 0 < y.re := by simpa [affine] using hb.re_pos_right
  have hz : 0 < z.re := by simpa [affine] using hb.re_pos_third
  have hreal : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      oldF t = newF t ∧ 2 * oldG t = 4 * newG t - X t * Y t * oldF t - Z t := by
    filter_upwards [eventually_pos_real_affine hx, eventually_pos_real_affine hy,
      eventually_pos_real_affine hz] with t htX htY htZ
    have hf := Real.symmetricEllipticRF_sq_landen htX htY htZ
    have hg := Real.symmetricEllipticRG_sq_landen htX htY htZ
    simpa only [oldF, oldG, newF, newG, A, V, W, X, Y, Z, affine_apply_ofReal] using
      And.intro hf hg
  have hf := eq_at_I_of_real_germ (fun w hw => (hold w hw).1)
    (fun w hw => (hnew w hw).1) hU h₀ hI (hreal.mono fun _ h => h.1)
  have hg := eq_at_I_of_real_germ (f := fun w => 2 * oldG w)
    (g := fun w => 4 * newG w - X w * Y w * oldF w - Z w)
    (fun w hw => analyticAt_const.mul (hold w hw).2)
    (fun w hw => ((analyticAt_const.mul (hnew w hw).2).sub
      (((analyticAt_affine x w).mul (analyticAt_affine y w)).mul (hold w hw).1)).sub
      (analyticAt_affine z w)) hU h₀ hI (hreal.mono fun _ h => h.2)
  simpa only [oldF, oldG, newF, newG, A, V, W, X, Y, Z, affine_apply_I] using And.intro hf hg

/-- DLMF 19.22.20 on a connected deformation from positive real inputs with all radicals,
squared nodes and poles on their prescribed branches. The same branch conditions apply
to the third root and the pole root. -/
@[dlmf 19.22.E20 "restricted to a connected deformation with explicit branch conditions"]
theorem symmetricEllipticRJ_sq_landen_of_preconnected {x y z p s : ℂ} (hs : s = 1 ∨ s = -1)
    {U : Set ℂ} (hU : IsPreconnected U) (h₀ : 0 ∈ U) (hI : I ∈ U)
    (hbranchZ : ∀ w ∈ U, IsBranchDomain (affine x w) (affine y w) (affine z w))
    (hbranchP : ∀ w ∈ U, IsBranchDomain (affine x w) (affine y w) (affine p w)) :
    (quadraticTransformationP s x y p ^ 2 - quadraticTransformationP (-s) x y p ^ 2) *
        symmetricEllipticRJ (x ^ 2) (y ^ 2) (z ^ 2) (p ^ 2) =
      2 * (quadraticTransformationP s x y p ^ 2 - (((x + y) / 2) ^ 2)) *
          symmetricEllipticRJ (((x + y) / 2) ^ 2) (quadraticTransformationP (-1) x y z ^ 2)
            (quadraticTransformationP 1 x y z ^ 2) (quadraticTransformationP s x y p ^ 2) -
        3 * symmetricEllipticRF (x ^ 2) (y ^ 2) (z ^ 2) +
        3 * symmetricEllipticRC (z ^ 2) (p ^ 2) := by
  let X := affine x
  let Y := affine y
  let Z := affine z
  let P := affine p
  let A (w : ℂ) := ((X w + Y w) / 2) ^ 2
  let V (w : ℂ) := quadraticTransformationP (-1) (X w) (Y w) (Z w) ^ 2
  let W (w : ℂ) := quadraticTransformationP 1 (X w) (Y w) (Z w) ^ 2
  let pole (sign w : ℂ) := quadraticTransformationP sign (X w) (Y w) (P w) ^ 2
  let f (w : ℂ) := (pole s w - pole (-s) w) *
    symmetricEllipticRJ (X w ^ 2) (Y w ^ 2) (Z w ^ 2) (P w ^ 2)
  let g (w : ℂ) := 2 * (pole s w - A w) * symmetricEllipticRJ (A w) (V w) (W w) (pole s w) -
    3 * symmetricEllipticRF (X w ^ 2) (Y w ^ 2) (Z w ^ 2) +
    3 * symmetricEllipticRC (Z w ^ 2) (P w ^ 2)
  have hpole (sign w : ℂ) (hw : w ∈ U) : AnalyticAt ℂ (pole sign) w :=
    (analyticAt_quadraticTransformationP (analyticAt_affine x w) (analyticAt_affine y w)
      (analyticAt_affine p w) (hbranchP w hw)).pow 2
  have hf : AnalyticOnNhd ℂ f U := by
    intro w hw
    have h := hbranchZ w hw
    have hp := Complex.sq_mem_slitPlane_of_re_pos (hbranchP w hw).re_pos_third
    exact ((hpole s w hw).sub (hpole (-s) w hw)).mul
      (analyticAt_third_kind ((analyticAt_affine x w).pow 2) ((analyticAt_affine y w).pow 2)
        ((analyticAt_affine z w).pow 2) ((analyticAt_affine p w).pow 2)
        (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_left)
            (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_right)
        (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_third) hp)
  have hg : AnalyticOnNhd ℂ g U := by
    intro w hw
    have h := hbranchZ w hw
    have hp := hbranchP w hw
    have hx := analyticAt_affine x w
    have hy := analyticAt_affine y w
    have hz := analyticAt_affine z w
    have ha := ((hx.add hy).div_const (c := (2 : ℂ))).pow 2
    have hRJ := analyticAt_third_kind ha
      ((analyticAt_quadraticTransformationP hx hy hz h).pow 2)
      ((analyticAt_quadraticTransformationP hx hy hz h).pow 2) (hpole s w hw)
      (mean_sq_mem_slitPlane h.re_pos_left h.re_pos_right) h.sub_node h.add_node
      (signed_node hp hs)
    have hRF := (analyticAt_first_second_kind (hx.pow 2) (hy.pow 2) (hz.pow 2)
      (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_left)
          (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_right)
      (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_third)).1
    have hRC := analyticAt_symmetricEllipticRC_comp (hz.pow 2) ((analyticAt_affine p w).pow 2)
      (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_third)
          (Complex.sq_mem_slitPlane_of_re_pos hp.re_pos_third)
    exact (((analyticAt_const.mul ((hpole s w hw).sub ha)).mul hRJ).sub
      (analyticAt_const.mul hRF)).add (analyticAt_const.mul hRC)
  have hb := hbranchZ 0 h₀
  have hx : 0 < x.re := by simpa [affine] using hb.re_pos_left
  have hy : 0 < y.re := by simpa [affine] using hb.re_pos_right
  have hz : 0 < z.re := by simpa [affine] using hb.re_pos_third
  have hp : 0 < p.re := by simpa [affine] using (hbranchP 0 h₀).re_pos_third
  have hreal : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f t = g t := by
    filter_upwards [eventually_pos_real_affine hx, eventually_pos_real_affine hy,
      eventually_pos_real_affine hz, eventually_pos_real_affine hp] with t htX htY htZ htP
    simpa only [f, g, pole, A, V, W, X, Y, Z, P, affine_apply_ofReal] using
      Real.symmetricEllipticRJ_sq_landen htX htY htZ htP hs
  simpa only [f, g, pole, A, V, W, X, Y, Z, P, affine_apply_I] using
    eq_at_I_of_real_germ hf hg hU h₀ hI hreal


/-- DLMF 19.22.19 on a connected deformation with explicit branch conditions.
Specializing the pole of the third-kind identity gives the distinguished third
argument of the second-kind integral. -/
@[dlmf 19.22.E19 "restricted to a connected deformation with explicit branch conditions"]
theorem symmetricEllipticRD_sq_landen_of_preconnected {x y z s : ℂ} (hs : s = 1 ∨ s = -1)
    {U : Set ℂ} (hU : IsPreconnected U) (h₀ : 0 ∈ U) (hI : I ∈ U)
    (hbranch : ∀ w ∈ U, IsBranchDomain (affine x w) (affine y w) (affine z w)) :
    (quadraticTransformationP s x y z ^ 2 - quadraticTransformationP (-s) x y z ^ 2) *
        symmetricEllipticRD (x ^ 2) (y ^ 2) (z ^ 2) =
      2 * (quadraticTransformationP s x y z ^ 2 - (((x + y) / 2) ^ 2)) *
          symmetricEllipticRD (((x + y) / 2) ^ 2) (quadraticTransformationP (-s) x y z ^ 2)
            (quadraticTransformationP s x y z ^ 2) -
        3 * symmetricEllipticRF (x ^ 2) (y ^ 2) (z ^ 2) + 3 / z := by
  have hz : 0 < z.re := by simpa only [affine_apply_I] using (hbranch I hI).re_pos_third
  have hzSq := Complex.sq_mem_slitPlane_of_re_pos hz
  have hroot : (z ^ 2) ^ (1 / 2 : ℂ) = z := by
    rw [pow_two, Carlson.mul_cpow_of_re_pos hz hz, cpow_half_mul_cpow_half]
  have hRC : symmetricEllipticRC (z ^ 2) (z ^ 2) = z⁻¹ := by
    rw [symmetricEllipticRC_eq_symmetricEllipticRF _ (not_isNegReal_of_mem_slitPlane hzSq),
      symmetricEllipticRF_self hzSq, show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg, hroot]
  have h := symmetricEllipticRJ_sq_landen_of_preconnected hs hU h₀ hI hbranch hbranch
  rw [hRC] at h
  rcases hs with rfl | rfl
  · simpa only [symmetricEllipticRD, div_eq_mul_inv] using h
  · rw [symmetricEllipticRJ_comm_right (((x + y) / 2) ^ 2)
      (quadraticTransformationP 1 x y z ^ 2) (quadraticTransformationP (-1) x y z ^ 2)] at h
    simpa only [neg_neg, symmetricEllipticRD, div_eq_mul_inv] using h

/-- The complete third-kind integral depends analytically on its three slit-plane arguments. -/
private lemma analyticAt_complete_third_kind {x y p : ℂ → ℂ} {q : ℂ}
    (hx : AnalyticAt ℂ x q) (hy : AnalyticAt ℂ y q) (hp : AnalyticAt ℂ p q)
    (hx' : x q ∈ slitPlane) (hy' : y q ∈ slitPlane) (hp' : p q ∈ slitPlane) :
    AnalyticAt ℂ (fun w => symmetricEllipticRJ 0 (x w) (y w) (p w)) q := by
  have ha : AnalyticAt ℂ (fun w => (3 * π / 4 : ℂ) *
      Carlson.carlsonR (-(3 / 2)) ![1 / 2, 1 / 2, 1] ![x w, y w, p w]) q := by
    refine analyticAt_const.mul (Carlson.analyticAt_carlsonR_comp analyticAt_const
      analyticAt_const ?_ (vec3_mem_carlsonRSlitDomain hx' hy' hp') ?_)
    · apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i <;> assumption
    · intro n hn
      have hre := congrArg Complex.re hn
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_re, neg_re, natCast_re,
        Complex.div_ofNat_re, one_re] at hre
      have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [hre, hn']
  refine ha.congr ?_
  have hxe := hx.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hx')
  have hye := hy.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hy')
  have hpe := hp.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hp')
  filter_upwards [hxe, hye, hpe] with w hwx hwy hwp
  rw [symmetricEllipticRJ_zero_left hwx hwy hwp,
    symmetricEllipticR_of_mem _ _ (vec3_mem_carlsonRSlitDomain hwx hwy hwp)]

/-- DLMF 19.22.4 on a connected deformation from positive real input roots and pole
root, with explicit branch conditions for the pole transformation. -/
@[dlmf 19.22.E4 "restricted to a connected deformation with explicit branch conditions"]
theorem symmetricEllipticRJ_zero_sq_of_preconnected {x y p s : ℂ} (hs : s = 1 ∨ s = -1)
    {U : Set ℂ} (hU : IsPreconnected U) (h₀ : 0 ∈ U) (hI : I ∈ U)
    (hbranch : ∀ w ∈ U, IsBranchDomain (affine x w) (affine y w) (affine p w)) :
    (quadraticTransformationP s x y p ^ 2 - quadraticTransformationP (-s) x y p ^ 2) *
        symmetricEllipticRJ 0 (x ^ 2) (y ^ 2) (p ^ 2) =
      2 * (quadraticTransformationP s x y p ^ 2 - (((x + y) / 2) ^ 2)) *
          symmetricEllipticRJ 0 (x * y) (((x + y) / 2) ^ 2)
            (quadraticTransformationP s x y p ^ 2) -
        3 * symmetricEllipticRF 0 (x * y) (((x + y) / 2) ^ 2) + 3 * π / (2 * p) := by
  let X := affine x
  let Y := affine y
  let P := affine p
  let A (w : ℂ) := ((X w + Y w) / 2) ^ 2
  let pole (sign w : ℂ) := quadraticTransformationP sign (X w) (Y w) (P w) ^ 2
  let f (w : ℂ) := (pole s w - pole (-s) w) *
    symmetricEllipticRJ 0 (X w ^ 2) (Y w ^ 2) (P w ^ 2)
  let g (w : ℂ) := 2 * (pole s w - A w) * symmetricEllipticRJ 0 (X w * Y w) (A w) (pole s w) -
    3 * symmetricEllipticRF 0 (X w * Y w) (A w) + 3 * π / (2 * P w)
  have hpole (sign w : ℂ) (hw : w ∈ U) : AnalyticAt ℂ (pole sign) w :=
    (analyticAt_quadraticTransformationP (analyticAt_affine x w) (analyticAt_affine y w)
      (analyticAt_affine p w) (hbranch w hw)).pow 2
  have hf : AnalyticOnNhd ℂ f U := by
    intro w hw
    have h := hbranch w hw
    exact ((hpole s w hw).sub (hpole (-s) w hw)).mul
      (analyticAt_complete_third_kind ((analyticAt_affine x w).pow 2)
        ((analyticAt_affine y w).pow 2) ((analyticAt_affine p w).pow 2)
        (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_left)
            (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_right)
        (Complex.sq_mem_slitPlane_of_re_pos h.re_pos_third))
  have hg : AnalyticOnNhd ℂ g U := by
    intro w hw
    have h := hbranch w hw
    have hx := analyticAt_affine x w
    have hy := analyticAt_affine y w
    have ha := ((hx.add hy).div_const (c := (2 : ℂ))).pow 2
    have hxy := Carlson.mul_mem_slitPlane_of_re_pos h.re_pos_left h.re_pos_right
    have hAs := mean_sq_mem_slitPlane h.re_pos_left h.re_pos_right
    have hRJ := analyticAt_complete_third_kind (hx.mul hy) ha (hpole s w hw)
      hxy hAs (signed_node h hs)
    have hRF := analyticAt_symmetricEllipticRF_zero_comp (hx.mul hy) ha hxy hAs
    have hpw : P w ≠ 0 := by
      intro hn
      have hh : 0 < (P w).re := h.re_pos_third
      rw [hn, zero_re] at hh
      exact (lt_irrefl 0) hh
    have hn : (2 : ℂ) * P w ≠ 0 := mul_ne_zero (by norm_num) hpw
    exact (((analyticAt_const.mul ((hpole s w hw).sub ha)).mul hRJ).sub
      (analyticAt_const.mul hRF)).add
      (analyticAt_const.div (analyticAt_const.mul (analyticAt_affine p w)) hn)
  have hb := hbranch 0 h₀
  have hx : 0 < x.re := by simpa [affine] using hb.re_pos_left
  have hy : 0 < y.re := by simpa [affine] using hb.re_pos_right
  have hp : 0 < p.re := by simpa [affine] using hb.re_pos_third
  have hreal : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f t = g t := by
    filter_upwards [eventually_pos_real_affine hx, eventually_pos_real_affine hy,
      eventually_pos_real_affine hp] with t htX htY htP
    simpa only [f, g, pole, A, X, Y, P, affine_apply_ofReal] using
      Real.symmetricEllipticRJ_zero_sq htX htY htP hs
  simpa only [f, g, pole, A, X, Y, P, affine_apply_I] using
    eq_at_I_of_real_germ hf hg hU h₀ hI hreal

end DLMF.EllipticIntegrals
