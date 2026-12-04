/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions

import all DLMF.Mathieu.PeriodicExpansion.StripExpansion
import all DLMF.Mathieu.PeriodicExpansion.TrigonometricExamples

/-!
# Expansions in series of Mathieu functions (DLMF §28.11)

A `2π`-periodic function analytic in a strip around the real axis expands in the Mathieu
functions `ce_n`, `se_n` for real `q` (all real `q` are normal values, DLMF §28.7). The
expansions of `1`, `cos 2mz`, `cos(2m+1)z`, `sin(2m+1)z`, `sin(2m+2)z` use the Fourier
coefficients of DLMF §28.4 (`mathieuFourierA`, `mathieuFourierB`).

## Main results

* `hasSum_mathieu_expansion`: the expansion of a `2π`-periodic function analytic in a strip
  `|ℑz| < c` in the functions `ce_n`, `se_n` (DLMF 28.11.1–28.11.2).
* `hasSum_one_mathieuCe`: `1 = 2 ∑_{n ≥ 0} A^{2n}_0(q) ce_{2n}(z, q)` (DLMF 28.11.3).
* `hasSum_cos_even_mathieuCe`, `hasSum_cos_odd_mathieuCe`: expansions of `cos 2mz` and
  `cos(2m+1)z` (DLMF 28.11.4, 28.11.5).
* `hasSum_sin_odd_mathieuSe`, `hasSum_sin_even_mathieuSe`: expansions of `sin(2m+1)z` and
  `sin(2m+2)z` (DLMF 28.11.6, 28.11.7).

## Implementation notes

DLMF only refers to the literature for expansions at exceptional (complex) values of `q`; they
are not formalized here.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology Real

namespace DLMF.Mathieu

/-- **DLMF 28.11.1–28.11.2**: let `f` be `2π`-periodic and analytic in the strip `|ℑz| < c`, and
`q` real. Then `f(z) = α₀ ce₀(z, q) + ∑_{n ≥ 1} (αₙ ceₙ(z, q) + βₙ seₙ(z, q))` with
`αₙ = π⁻¹ ∫₀^{2π} f(x) ceₙ(x, q) dx`, `βₙ = π⁻¹ ∫₀^{2π} f(x) seₙ(x, q) dx`; the series converges
absolutely and uniformly on compact subsets of the strip. -/
@[dlmf 28.11.E1, dlmf 28.11.E2]
theorem hasSum_mathieu_expansion {f : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : DifferentiableOn ℂ f {z | |z.im| < c})
    (hper : ∀ z, |z.im| < c → f (z + 2 * π) = f z) (q : ℝ) :
    let α : ℕ → ℂ := fun n => 1 / π * ∫ x in (0 : ℝ)..2 * π, f x * mathieuCe n x q
    let β : ℕ → ℂ := fun n => 1 / π * ∫ x in (0 : ℝ)..2 * π, f x * mathieuSe n x q
    let term : ℕ → ℂ → ℂ := fun n z =>
      α n * mathieuCe n z q + if n = 0 then 0 else β n * mathieuSe n z q
    (∀ z, |z.im| < c → HasSum (fun n => term n z) (f z)) ∧
      (∀ z, |z.im| < c → Summable fun n => ‖term n z‖) ∧
      TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N, term n z) f atTop
        {z | |z.im| < c} := by
  exact hasSum_periodicMathieu_expansion hc hf hper q

/-- **DLMF 28.11.3**: `1 = 2 ∑_{n ≥ 0} A^{2n}_0(q) ce_{2n}(z, q)` (real `q`, `z ∈ ℂ`). -/
@[dlmf 28.11.E3]
theorem hasSum_one_mathieuCe (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => 2 * mathieuFourierA (2 * n) 0 q * mathieuCe (2 * n) z q) 1 := by
  exact hasSum_one_periodicMathieu q z

/-- **DLMF 28.11.4**: `cos 2mz = ∑_{n ≥ 0} A^{2n}_{2m}(q) ce_{2n}(z, q)`, `m ≠ 0`. -/
@[dlmf 28.11.E4]
theorem hasSum_cos_even_mathieuCe {m : ℕ} (hm : m ≠ 0) (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => mathieuFourierA (2 * n) (2 * m) q * mathieuCe (2 * n) z q)
      (Complex.cos (2 * m * z)) := by
  exact hasSum_cos_even_periodicMathieu hm q z

/-- **DLMF 28.11.5**: `cos(2m+1)z = ∑_{n ≥ 0} A^{2n+1}_{2m+1}(q) ce_{2n+1}(z, q)`. -/
@[dlmf 28.11.E5]
theorem hasSum_cos_odd_mathieuCe (m : ℕ) (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => mathieuFourierA (2 * n + 1) (2 * m + 1) q * mathieuCe (2 * n + 1) z q)
      (Complex.cos ((2 * m + 1) * z)) := by
  exact hasSum_cos_odd_periodicMathieu m q z

/-- **DLMF 28.11.6**: `sin(2m+1)z = ∑_{n ≥ 0} B^{2n+1}_{2m+1}(q) se_{2n+1}(z, q)`. -/
@[dlmf 28.11.E6]
theorem hasSum_sin_odd_mathieuSe (m : ℕ) (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => mathieuFourierB (2 * n + 1) (2 * m + 1) q * mathieuSe (2 * n + 1) z q)
      (Complex.sin ((2 * m + 1) * z)) := by
  exact hasSum_sin_odd_periodicMathieu m q z

/-- **DLMF 28.11.7**: `sin(2m+2)z = ∑_{n ≥ 0} B^{2n+2}_{2m+2}(q) se_{2n+2}(z, q)`. -/
@[dlmf 28.11.E7]
theorem hasSum_sin_even_mathieuSe (m : ℕ) (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => mathieuFourierB (2 * n + 2) (2 * m + 2) q * mathieuSe (2 * n + 2) z q)
      (Complex.sin ((2 * m + 2) * z)) := by
  exact hasSum_sin_even_periodicMathieu m q z

end DLMF.Mathieu
