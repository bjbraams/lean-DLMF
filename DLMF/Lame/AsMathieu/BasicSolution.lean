module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Lame.AsMathieu.EllipticData
import DLMFMathlib.Analysis.ODE.SturmLiouville
import DLMFMathlib.Analysis.ODE.ParameterDependence

/-!
# Continuous dependence of the reflected initial-value problem

For a fixed choice of endpoint parity we solve the reflected Lamé equation with potential
`lameMathieuPotential`. The solution and its spatial derivative depend continuously on the
modulus, spectral parameter and position. Evaluation at `π/2` gives a continuous characteristic
function.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Lame

/-- The solution of the reflected equation with the initial data prescribed by parity. -/
private def limitBasicSolution (θ : ℝ) (odd : Bool) (k a : ℝ) : ℝ → ℝ :=
  ODE.basicSolution (lameMathieuPotential θ k) odd a

/-- The reflected potential depends continuously on modulus and position. -/
private theorem continuous_lameMathieuPotential (θ k : ℝ) :
    Continuous (lameMathieuPotential θ k) := by
  have h : Continuous (fun x : ℝ => (k, x)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using (continuous_uncurry_lameMathieuPotential θ).comp h

/-- The basic solution satisfies the initial conditions and the reflected differential equation.
-/
private theorem limitBasicSolution_initial_and_isSol (θ : ℝ) (odd : Bool) (k a : ℝ) :
    limitBasicSolution θ odd k a 0 = ODE.basicInitValue odd ∧
      deriv (limitBasicSolution θ odd k a) 0 = ODE.basicInitSlope odd ∧
      ODE.IsSturmLiouvilleSolution (lameMathieuPotential θ k) a (limitBasicSolution θ odd k a) :=
  ODE.basicSolution_initial_and_isSol (continuous_lameMathieuPotential θ k) odd a

/-- The solution and its derivative vary continuously with parameters on bounded position
intervals. -/
private theorem continuousOn_limitBasicSolution_pair (θ : ℝ) (odd : Bool) {R : ℝ}
    (hR : 0 < R) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
      (limitBasicSolution θ odd p.1.1 p.1.2 p.2,
        deriv (limitBasicSolution θ odd p.1.1 p.1.2) p.2))
      (univ ×ˢ Icc (-R) R) := by
  let V (p : ℝ × ℝ) (t : ℝ) : ℂ := (p.2 - lameMathieuPotential θ p.1 t : ℝ)
  let W (p : ℝ × ℝ) (t : ℝ) : ℂ := limitBasicSolution θ odd p.1 p.2 t
  let W' (p : ℝ × ℝ) (t : ℝ) : ℂ := (deriv (limitBasicSolution θ odd p.1 p.2) t : ℝ)
  have hc : Continuous (Function.uncurry V) := Complex.continuous_ofReal.comp
    (continuous_fst.snd.sub ((continuous_uncurry_lameMathieuPotential θ).comp
      (continuous_fst.fst.prodMk continuous_snd)))
  have hW : Continuous (fun p => W p 0) := by
    have H (p : ℝ × ℝ) : W p 0 = (ODE.basicInitValue odd : ℂ) := by
      exact congrArg Complex.ofReal (limitBasicSolution_initial_and_isSol θ odd p.1 p.2).1
    simp only [H, continuous_const]
  have hW' : Continuous (fun p => W' p 0) := by
    have H (p : ℝ × ℝ) : W' p 0 = (ODE.basicInitSlope odd : ℂ) := by
      exact congrArg Complex.ofReal (limitBasicSolution_initial_and_isSol θ odd p.1 p.2).2.1
    simp only [H, continuous_const]
  have H := ODE.continuousOn_parametric_linear_ode (U := (univ : Set (ℝ × ℝ)))
    (a := -R) (b := R) (t₀ := 0) ⟨neg_nonpos.mpr hR.le, hR.le⟩ (by linarith)
    (p := fun _ _ => 0) (q := V) (w := W) (v := W') continuousOn_const hc.continuousOn
    hW.continuousOn hW'.continuousOn (fun p _ t _ => by
      have h := (limitBasicSolution_initial_and_isSol θ odd p.1 p.2).2.2
      refine ⟨((h.hasDerivAt t).ofReal_comp).hasDerivWithinAt, ?_⟩
      refine ((h.2 t).ofReal_comp).hasDerivWithinAt.congr_deriv ?_
      dsimp only [V, W, W']
      push_cast
      ring)
  simpa only [W, W', Function.uncurry_def, Function.comp_apply, ofReal_re] using
    (Complex.continuous_re.comp_continuousOn H.1).prodMk
      (Complex.continuous_re.comp_continuousOn H.2.1)

/-- The solution and derivative depend jointly continuously on both parameters and position. -/
private theorem continuous_limitBasicSolution_pair (θ : ℝ) (odd : Bool) :
    Continuous (fun p : (ℝ × ℝ) × ℝ =>
      (limitBasicSolution θ odd p.1.1 p.1.2 p.2,
        deriv (limitBasicSolution θ odd p.1.1 p.1.2) p.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let R := |p.2| + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  apply (continuousOn_limitBasicSolution_pair θ odd hR).continuousAt
  have hr₁ : -R < p.2 := by dsimp only [R]; linarith [neg_abs_le p.2]
  have hr₂ : p.2 < R := by dsimp only [R]; linarith [le_abs_self p.2]
  exact prod_mem_nhds univ_mem (Icc_mem_nhds hr₁ hr₂)

/-- The basic solution is jointly continuous in modulus, spectral parameter and position. -/
private theorem continuous_limitBasicSolution (θ : ℝ) (odd : Bool) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => limitBasicSolution θ odd p.1.1 p.1.2 p.2) :=
  (continuous_limitBasicSolution_pair θ odd).fst

/-- The spatial derivative is jointly continuous in modulus, spectral parameter and position. -/
private theorem continuous_deriv_limitBasicSolution (θ : ℝ) (odd : Bool) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => deriv (limitBasicSolution θ odd p.1.1 p.1.2) p.2) :=
  (continuous_limitBasicSolution_pair θ odd).snd

/-- The boundary characteristic at `π/2` for the two specified endpoint parities. -/
private def limitCharacteristic (θ : ℝ) (oddRight oddLeft : Bool) (k a : ℝ) : ℝ :=
  ODE.sturmCharacteristic (lameMathieuPotential θ k) (π / 2) oddRight oddLeft a

/-- The boundary characteristic varies continuously with the modulus and spectral parameter. -/
private theorem continuous_limitCharacteristic (θ : ℝ) (oddRight oddLeft : Bool) :
    Continuous (fun p : ℝ × ℝ => limitCharacteristic θ oddRight oddLeft p.1 p.2) := by
  have h : Continuous (fun p : ℝ × ℝ => (p, (π / 2 : ℝ))) :=
    continuous_id.prodMk continuous_const
  cases oddLeft
  · simpa only [Function.comp_def, limitCharacteristic, ODE.sturmCharacteristic_def,
      Bool.false_eq_true, ↓reduceIte, limitBasicSolution] using
      (continuous_deriv_limitBasicSolution θ oddRight).comp h
  · simpa only [Function.comp_def, limitCharacteristic, ODE.sturmCharacteristic_def,
      ↓reduceIte, limitBasicSolution] using
      (continuous_limitBasicSolution θ oddRight).comp h

end DLMF.Lame
