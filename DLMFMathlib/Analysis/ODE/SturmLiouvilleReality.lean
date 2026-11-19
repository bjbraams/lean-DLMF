/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Reality of a Sturm–Liouville spectral parameter

For `u' = v` and `v' = (q - c) u - (p' / p) v`, with positive real weight `p` and real
potential `q`, the imaginary flux `p Im(v conj(u))` has derivative `-Im(c) p ‖u‖²`.
If this flux vanishes at the finite endpoint and at infinity, a nonreal parameter `c`
forces the solution to vanish. The proof normalizes the flux to a monotone function,
so no global integrability hypotheses are needed.
-/

public noncomputable section
open Complex Filter Set
open scoped Topology ComplexConjugate

namespace ODE
/-- The imaginary Lagrange flux of a weighted Sturm–Liouville solution has derivative
`-Im(c) p ‖u‖²`, for real potential and nonzero real weight. Derivatives are taken within
an arbitrary real set, so one-sided endpoints are included. -/
theorem hasDerivWithinAt_sturmLiouville_flux
    {u v : ℝ → ℂ} {p : ℝ → ℝ} {q p' x : ℝ} {c : ℂ} {s : Set ℝ}
    (hp : HasDerivWithinAt p p' s x) (hu : HasDerivWithinAt u (v x) s x)
    (hv : HasDerivWithinAt v (((q : ℂ) - c) * u x - ((p' / p x : ℝ) : ℂ) * v x) s x)
    (hp0 : p x ≠ 0) :
    HasDerivWithinAt (fun t : ℝ => p t * (v t * conj (u t)).im)
      (-c.im * p x * normSq (u x)) s x := by
  have hprod := hv.fun_mul hu.star
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x hprod
  have h := hp.fun_mul him
  have he : p' * (v x * conj (u x)).im + p x *
      ((((q : ℂ) - c) * u x - ((p' / p x : ℝ) : ℂ) * v x) *
        conj (u x) + v x * conj (v x)).im = -c.im * p x * normSq (u x) := by
    simp only [add_im, mul_re, mul_im, sub_re, ofReal_re, sub_im, ofReal_im, zero_sub,
      conj_re, conj_im,
      Complex.normSq_apply]
    field_simp [hp0]
    ring
  have h' : HasDerivWithinAt (fun t : ℝ => p t * (v t * conj (u t)).im)
      (p' * (v x * conj (u x)).im + p x *
        ((((q : ℂ) - c) * u x - ((p' / p x : ℝ) : ℂ) * v x) *
          conj (u x) + v x * conj (v x)).im) s x := by
    simpa only [Function.comp_def, Complex.star_def, Complex.imCLM_apply] using h
  exact he ▸ h'

/-- A weighted Sturm–Liouville solution with positive real weight, real potential and
nonreal spectral parameter vanishes on an open half-line when its imaginary Lagrange
flux vanishes at both endpoints. Only one-sided derivatives at the finite endpoint are
required; no integrability assumption on the solution is imposed. -/
theorem eq_zero_on_Ioi_of_sturmLiouville_nonreal_parameter
    {u v : ℝ → ℂ} {p p' q : ℝ → ℝ} {c : ℂ} {a : ℝ}
    (hp : ∀ t ∈ Ici a, HasDerivWithinAt p (p' t) (Ici a) t)
    (hu : ∀ t ∈ Ici a, HasDerivWithinAt u (v t) (Ici a) t)
    (hv : ∀ t ∈ Ici a, HasDerivWithinAt v
      (((q t : ℂ) - c) * u t - ((p' t / p t : ℝ) : ℂ) * v t) (Ici a) t)
    (hpos : ∀ t ∈ Ici a, 0 < p t) (hc : c.im ≠ 0)
    (hleft : p a * (v a * conj (u a)).im = 0)
    (hright : Tendsto (fun t : ℝ => p t * (v t * conj (u t)).im) atTop (𝓝 0)) :
    ∀ t ∈ Ioi a, u t = 0 := by
  let G : ℝ → ℝ := fun t => p t * (v t * conj (u t)).im / (-c.im)
  have hG (t : ℝ) (ht : t ∈ Ici a) :
      HasDerivWithinAt G (p t * normSq (u t)) (Ici a) t := by
    have h := (hasDerivWithinAt_sturmLiouville_flux (hp t ht) (hu t ht) (hv t ht)
      (hpos t ht).ne').div_const (-c.im)
    have he : (-c.im * p t * normSq (u t)) / (-c.im) = p t * normSq (u t) := by
      field_simp [hc]
    exact he ▸ h
  have hGAt (t : ℝ) (ht : t ∈ Ioi a) : HasDerivAt G (p t * normSq (u t)) t :=
    (hG t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hmono : MonotoneOn G (Ici a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      (fun t ht => (hG t ht).continuousWithinAt)
    · intro t ht
      rw [interior_Ici] at ht
      exact (hGAt t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact mul_nonneg (hpos t ht.le).le (normSq_nonneg _)
  have hGleft : G a = 0 := by dsimp only [G]; rw [hleft, zero_div]
  have hGright : Tendsto G atTop (𝓝 0) := by
    simpa only [zero_div] using hright.div_const (-c.im)
  have hzero (t : ℝ) (ht : t ∈ Ici a) : G t = 0 := by
    have hle : G t ≤ 0 := by
      apply ge_of_tendsto hGright
      filter_upwards [eventually_ge_atTop t] with s hs
      exact hmono ht (ht.trans hs) hs
    have hge := hmono (show a ∈ Ici a from le_rfl) ht ht
    rw [hGleft] at hge
    exact le_antisymm hle hge
  intro t ht
  have heq : G =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hzero s hs.le
  have hprod : p t * normSq (u t) = 0 := by
    rw [← (hGAt t ht).deriv, heq.deriv_eq, deriv_const]
  exact normSq_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (hpos t ht.le).ne')


end ODE
