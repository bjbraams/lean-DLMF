/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi
import DLMF.Confluent.BasicProperties.Continuity
import DLMF.Confluent.Regularized
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties
import DLMFMathlib.Analysis.Complex.NonInteger

/-!
# Complex conjugation of Tricomi's function

## Main results

* `conj_kummerU`: `conj U(a,b,z) = U(conj a, conj b, conj z)` on the slit plane.
-/

public section

open Complex Filter Set
open scoped Real Topology Nat ComplexConjugate
open DLMF.Hypergeometric

noncomputable section

namespace DLMF.Confluent

/-- Tricomi's function commutes with complex conjugation on the slit plane. -/
theorem conj_kummerU (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    conj (kummerU a b z) = kummerU (conj a) (conj b) (conj z) := by
  have hz0 := slitPlane_ne_zero hz
  have hcz : conj z ≠ 0 := (map_ne_zero _).mpr hz0
  have harg : z.arg ≠ π := slitPlane_arg_ne_pi hz
  have key : ∀ c ∈ integerComplement,
      conj (kummerU a c z) = kummerU (conj a) (conj c) (conj z) := by
    intro c hc
    have hcz' := forall_of_mem_integerComplement hc
    have hcc : ∀ k : ℤ, conj c ≠ k := fun k h => hcz' k (by
      simpa using congrArg conj h)
    rw [kummerU_eq_connection _ _ _ hcz', kummerU_eq_connection _ _ _ hcc,
      kummerUConnection, kummerUConnection]
    simp only [map_add, map_mul, map_div₀, map_sub, map_one, map_ofNat, ← Gamma_conj,
      conj_kummerM, conj_cpow _ _ harg, Complex.conj_conj]
  refine eq_of_continuousAt_of_integerComplement (f := fun c => conj (kummerU a c z))
    (g := fun c => kummerU (conj a) (conj c) (conj z)) ?_ ?_ key
  · exact continuous_conj.continuousAt.comp
      (continuousAt_kummerU_comp continuousAt_const continuousAt_id hz0)
  · exact continuousAt_kummerU_comp continuousAt_const continuous_conj.continuousAt hcz

end DLMF.Confluent

end
