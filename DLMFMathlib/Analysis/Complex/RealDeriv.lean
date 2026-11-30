/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Imaginary parts of complex derivatives on the real axis

`HasDerivAt.imag_of_complex` restricts the imaginary part of a complex derivative to the
real axis. Consequently, a function real-valued near a real point has real derivative there.
-/

public noncomputable section

open Complex Filter
open scoped Topology

/-- A complex derivative restricts to the derivative of the imaginary part on the real axis. -/
theorem HasDerivAt.imag_of_complex {f : ℂ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t : ℝ => (f t).im) f'.im x := by
  simpa only [neg_mul, neg_re, I_mul_re, neg_neg] using (hf.const_mul (-I)).real_of_complex

/-- A function real-valued along the real axis has real complex derivative there. -/
theorem HasDerivAt.im_eq_zero_of_eventually_im_eq_zero {f : ℂ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hreal : (fun t : ℝ => (f t).im) =ᶠ[𝓝 x] 0) : f'.im = 0 := by
  calc
    f'.im = _root_.deriv (fun t : ℝ => (f t).im) x := hf.imag_of_complex.deriv.symm
    _ = _root_.deriv (fun _ : ℝ => (0 : ℝ)) x := hreal.deriv_eq
    _ = 0 := deriv_const x 0

