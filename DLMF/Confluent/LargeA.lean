/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Confluent.LargeA.OscillatorComparison
public import DLMF.Confluent.LargeA.AsymptoticLimits

/-!
# Kummer's and Tricomi's functions for large negative `a`

Following Beals–Wong §13.2, the substitution `u(s) = s^{c-1/2} e^{-s²/(8κ)} 𝐌(c/2 - κ, c, s²/(4κ))`
turns Kummer's equation into the perturbed oscillator `u'' + u = g u` with
`g = ((c-1)² - 1/4)/s² + s²/(16κ²)` (`hasDerivAt_largeAU'`). As `κ → +∞` its data at a fixed
point converge, by a Tannery argument (`tendsto_regularizedConfluent_sub_div`), to those of
`u₀(s) = 2^{c-1} √s J_{c-1}(s)`, which solves the same equation with `g₀ = ((c-1)² - 1/4)/s²`.
The Volterra estimate `ODE.norm_sub_oscFree_le'` on `[s₀, S]`, with `s₀` large and then `κ`
large, gives `u_κ(S) - u₀(S) → 0` along `S = 2√(κx)` (`tendsto_largeAU_sub_largeAU0`), and the
Bessel asymptotics 10.7.8 give the cosine form.

## Main results

* `tendsto_regularizedConfluent_atBot`: the Erdélyi–Schmidt–Fejér asymptotics
  (Beals–Wong (8.1.12)) `√π ((c/2 - a)x)^{c/2-1/4} e^{-x/2} 𝐌(a, c, x)
  - cos(2√((c/2 - a)x) - cπ/2 + π/4) → 0` as `a → -∞`, for every real `c`.
* `tendsto_regularizedConfluent_atBot_besselJ`: the Bessel form (a weak form of DLMF 13.8.9).
* `tendsto_kummerU_atBot`: Beals–Wong (8.2.10) for non-integer `c` (compare DLMF 13.8.10).
* `laguerrePolynomialL_fejer`: Fejér's formula for Laguerre polynomials (Szegő (8.22.4)).

All error terms here are `o(1)`; the sharper `O(|a|^{-1/2})` rates of Beals–Wong and DLMF
(13.8.9, 13.8.10, 18.15.14) are proved in `DLMF.Confluent.LargeASharp`.

## Submodules

* `DLMF.Confluent.LargeA.OscillatorComparison`.
* `DLMF.Confluent.LargeA.AsymptoticLimits`.
-/
