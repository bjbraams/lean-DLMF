/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import DLMF.Confluent.Regularized
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Joint entire dependence of regularized Kummer functions

Olver, *Asymptotics and Special Functions*, Chapter 7, §9, pp. 254–258,
synopsis O-7.15. The function is Mathlib's canonical reciprocal-Gamma series;
there is no ordinary-function evaluation at a singular lower parameter. Joint
continuity and holomorphy in each coordinate give joint holomorphy by TauCeti's
Osgood theorem on polydiscs.
-/

public section

namespace DLMF.Confluent

/-- The regularized Kummer series is jointly entire in both parameters and its argument.
Olver, Chapter 7, §9, pp. 254–258, synopsis O-7.15. -/
theorem differentiable_regularizedKummer_parameters_argument :
    Differentiable ℂ (fun p : ℂ × ℂ × ℂ =>
      Complex.regularizedHGFun {p.1} {p.2.1} p.2.2) := by
  let f := fun v : Fin 3 → ℂ => Complex.regularizedHGFun {v 0} {v 1} (v 2)
  have hcoords : Continuous (fun v : Fin 3 → ℂ => (v 0, v 1, v 2)) :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  have hc : Continuous f := by
    simpa only [Function.comp_def] using continuous_regularizedConfluent.comp hcoords
  have ha : AnalyticOnNhd ℂ f Set.univ := by
    refine hc.continuousOn.analyticOnNhd_of_differentiableAt_update isOpen_univ ?_
    intro v _ i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · have h := (analyticOnNhd_regularizedConfluent_a (v 1) (v 2) (v 0)
        (Set.mem_univ _)).differentiableAt
      simpa [f, Function.update] using h
    · have h := (analyticOnNhd_regularizedConfluent_b (v 0) (v 2) (v 1)
        (Set.mem_univ _)).differentiableAt
      simpa [f, Function.update] using h
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      have h := (Complex.analyticAt_regularizedHGFun_of_card_le
        (a := {v 0}) (b := {v 1}) (by simp) (v 2)).differentiableAt
      simpa [f, Function.update] using h
  have hd : Differentiable ℂ (fun p : ℂ × ℂ × ℂ => ![p.1, p.2.1, p.2.2]) := by
    refine differentiable_pi.mpr (Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j))
    · simp
    · simp
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      simp
  have hfd : Differentiable ℂ f := differentiableOn_univ.mp ha.differentiableOn
  simpa [Function.comp_def, f] using hfd.comp hd

end DLMF.Confluent
