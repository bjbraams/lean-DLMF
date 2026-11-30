/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.EulerHalfLine

/-!
# Euler's integral on the ray from one to infinity

The substitution `t = 1/u` gives the transformed Euler representation on the
entire principal cut plane. Both endpoint conditions are retained, and absolute
integrability is stated separately. Mathlib's Jacobian change of variables translates
the proved half-line kernel. Source: Kristensson, *Second Order
Differential Equations*, Chapter 5, Corollary 5.2, p. 79.

## Main results

* `integrableOn_transformedEulerKernel`: Absolute integrability of the Euler kernel after the
  substitution `t=1/u`
* `regularizedGaussHypergeometric_eq_integral_Ioi_one`: The transformed Euler integral for the
  principal regularized Gauss function
-/

public noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace DLMF.Hypergeometric

/-- Translating the Euler half-line kernel by one gives the kernel on `(1, ∞)`,
with unchanged absolute integrability and value. -/
private theorem integrableOn_integral_transformedEulerKernel {a b c z : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hz : z ∈ cutPlane) :
    let K := fun t : ℝ => (t : ℂ) ^ (a - c) *
      ((t : ℂ) - 1) ^ (c - b - 1) * ((t : ℂ) - z) ^ (-a)
    IntegrableOn K (Ioi 1) ∧
      (∫ t in Ioi 1, K t) =
        Gamma (c - b) * Gamma b * regularizedGaussHypergeometric a b c z := by
  intro K
  let f : ℝ → ℝ := fun u => 1 + u
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f 1 (Ioi 0) u :=
    fun u _ => ((hasDerivAt_id u).const_add 1).hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := fun _ _ _ _ h => add_left_cancel h
  have himage : f '' Ioi 0 = Ioi 1 := by
    ext t
    refine ⟨fun ⟨u, hu, h⟩ => ?_, fun ht => ⟨t - 1, ?_, ?_⟩⟩
    · change 1 + u = t at h
      rw [← h]
      exact lt_add_of_pos_right 1 hu
    · exact sub_pos.mpr ht
    · dsimp only [f]
      ring
  have hK : (fun u : ℝ => |(1 : ℝ)| • K (f u)) = eulerHalfLineKernel a (c - b) b (1 - z) := by
    funext u
    simp only [K, f, abs_one, one_smul, ofReal_add, ofReal_one,
      eulerHalfLineKernel]
    rw [show a - (c - b) - b = a - c by ring, show 1 + (u : ℂ) - 1 = u by ring,
      show 1 + (u : ℂ) - z = 1 - z + u by ring]
    ring
  obtain ⟨hi, he⟩ := eulerHalfLine_integrable_integral_of_mem_slitPlane (p := a) hcb hb hz
  rw [sub_add_cancel, sub_sub_cancel] at he
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj K
  have hcovI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj K
  rw [himage, hK] at hcov hcovI
  exact ⟨hcovI.mpr hi, hcov.trans he⟩

/-- Absolute integrability of the Euler kernel after the substitution `t=1/u`.
The lower endpoint has exponent `c-b-1`, while the tail has exponent `-b-1`.
Kristensson, Chapter 5, Corollary 5.2, p. 79. -/
theorem integrableOn_transformedEulerKernel {a b c z : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hz : z ∈ cutPlane) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - c) *
      ((t : ℂ) - 1) ^ (c - b - 1) * ((t : ℂ) - z) ^ (-a)) (Ioi 1) := by
  exact (integrableOn_integral_transformedEulerKernel hb hcb hz).1

/-- The transformed Euler integral for the principal regularized Gauss function.
Multiplying by `Gamma(c)` gives the ordinary book normalization. All powers use
the principal logarithm; the cut-plane hypothesis keeps `t-z` off its cut for
`t>1`. Kristensson, Chapter 5, Corollary 5.2, p. 79. -/
theorem regularizedGaussHypergeometric_eq_integral_Ioi_one {a b c z : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hz : z ∈ cutPlane) :
    regularizedGaussHypergeometric a b c z =
      (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (a - c) *
        ((t : ℂ) - 1) ^ (c - b - 1) * ((t : ℂ) - z) ^ (-a)) /
          (Gamma b * Gamma (c - b)) := by
  rw [(integrableOn_integral_transformedEulerKernel hb hcb hz).2]
  field_simp [Gamma_ne_zero_of_re_pos hb, Gamma_ne_zero_of_re_pos hcb]

end DLMF.Hypergeometric
