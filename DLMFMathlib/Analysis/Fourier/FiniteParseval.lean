/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Parseval identities for the finite discrete Fourier transform

Andrews, Askey and Roy, *Special Functions*, §1.10, pp. 41–43.
Mathlib's `ZMod.dft` has negative Fourier
sign; the source has positive sign. Reflection of the frequency index converts
one convention to the other and leaves these finite sums unchanged.
-/

public section

namespace ZMod

/-- The finite Fourier transform scales the Hermitian inner product by the group order.
Andrews–Askey–Roy, *Special Functions*, §1.10, pp. 41–43.
The order must be nonzero so that `ZMod N` is finite. -/
theorem sum_dft_mul_conj_dft {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    (∑ k : ZMod N, dft f k * star (dft g k)) =
      (N : ℂ) * ∑ k : ZMod N, f k * star (g k) := by
  have hg : ∀ j : ZMod N, ∑ k : ZMod N, stdAddChar (j * k) * dft g k = (N : ℂ) * g j := by
    intro j
    have h := congrFun (dft_dft g) (-j)
    simp only [dft_apply, smul_eq_mul, neg_neg] at h ⊢
    simpa [mul_comm] using h
  simp only [dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (N : ℂ) * (f j * star (g j)) = f j * star ((N : ℂ) * g j) by
    simp only [star_mul', Complex.star_def, Complex.conj_natCast]; ring, ← hg j]
  simp only [dft_apply, smul_eq_mul, star_sum, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AddChar.map_neg_eq_conj]
  simp [mul_comm, mul_left_comm]

/-- Parseval's finite Fourier norm identity with the unnormalized transform.
Andrews–Askey–Roy, *Special Functions*, §1.10, pp. 41–43.
-/
theorem sum_norm_dft_sq {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k : ZMod N, ‖dft f k‖ ^ 2) = (N : ℝ) * ∑ k : ZMod N, ‖f k‖ ^ 2 := by
  have h := congrArg Complex.re (sum_dft_mul_conj_dft f f)
  simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using h

end ZMod
