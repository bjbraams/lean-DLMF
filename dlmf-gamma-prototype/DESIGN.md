# Linking DLMF entries to Lean formalizations

## Reader experience

Add a **Formalizations** field to the existing ⓘ panel for entries with reviewed links.
Each link identifies a Lean declaration and its library, with a short qualifier where
the scope matters. The declaration documentation gives readers the statement and
surrounding API. A pinned source link gives them the revision used to review the mapping.

Open the HTML file in a browser to try the panel. It opens at Euler’s limit formula
with its information expanded. The other panels show the reflection formula and the
two Gamma identities at positive integers. All five links are to Mathlib. The YAML
file contains the catalog records used in this example.
[Browser prototype](DLMFFormalizationsDemo.html) · [Example manifest](DLMFFormalizationsDemo.yaml)

## What a link can mean

**Parts, alternatives, and combinations.** One numbered entry may contain several claims.
The links for 5.4.1 lead directly to the value at 1 and the factorial identity. The
factorial theorem also gives the first equality at $n=0$. In 5.8.1 the complex theorem
covers the stated domain and the real theorem is a specialization. A catalog needs to
express when several declarations establish distinct parts, when they give alternative
formalizations of the same claim, and when they are needed together. One Lean
declaration may also serve several DLMF entries.
[DLMF 5.4.1](https://dlmf.nist.gov/5.4.E1) · [DLMF 5.8.1](https://dlmf.nist.gov/5.8.E1)

**Branches and other conventions.** Give the convention and the region where the
correspondence holds. For 4.2.7, DLMF describes both boundary values of the logarithm on
the negative real axis. Mathlib’s pointwise logarithm takes the upper value there, and
Mathlib provides separate theorems for the upper and lower limits. The panel could link
each limit with its side stated explicitly. A normalization difference may call for a
rescaling formula or a link to a translation lemma. A convention outside the stated
domain has a different effect. In 5.8.1, Mathlib’s assignment of zero to Gamma at the
excluded poles leaves the full match on DLMF’s domain intact.
[DLMF 4.2.7](https://dlmf.nist.gov/4.2.E7) ·
[Mathlib’s complex logarithm](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Complex/Log.html#Complex.log)

**More general statements and different representations.** State how to recover
the DLMF formula. Mathlib’s Chebyshev recurrence for $U_n$ is a polynomial identity
over any commutative ring, with integer indices. Taking real coefficients and
evaluating at $x$ gives the function identity for the $U_n$ row of the DLMF
recurrence table. The theorem generalizes that row, which is only one part of the table.
[DLMF Table 18.9.1](https://dlmf.nist.gov/18.9.T1) ·
[Mathlib’s Chebyshev recurrence](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Chebyshev.html#Polynomial.Chebyshev.U_add_one)

**Partial or related results.** Say what is covered, for example positive real
arguments, a smaller complex sector, or a fixed parameter where DLMF’s estimate is
uniform. Distinguish a definition, a prerequisite, and a theorem establishing the
formula. Attach a related result with a label that explains its role. When a
correspondence requires a substantive change of variables, analytic continuation,
or an equivalence between definitions, a checked translation lemma can support the link.

## Catalog records

The small YAML example uses a single `relation` field. A production catalog should
record the following independently so labels such as **Second equality** and
**More general theorem** can apply to the same link.

- **DLMF location.** The official permalink, reviewed DLMF release, and optional
  locator such as *second equality*, *row for the second-kind Chebyshev polynomials*,
  or *paragraph following the equation*. Include hypotheses from surrounding prose
  when reviewing the match. The existing permalink remains the public link.
  [DLMF citation and permalink guide](https://dlmf.nist.gov/help/cite)
- **Lean declarations.** The library, repository revision, fully qualified names, and
  links to source and documentation. Identify each declaration’s role and group
  declarations when they are needed together. Treat documentation that follows the
  current library release as a convenience alongside the pinned source.
- **Coverage and translation.** The part of the entry and the domain covered, the
  relationship to the DLMF claim, and any branch, normalization, or exceptional-value
  convention that matters. Write a brief reader-facing qualification and link any
  available translation lemma.
- **Verification.** Record the Lean proof status and the review of the mathematical
  correspondence separately. A check at the pinned revision can detect admissions
  in the proof’s dependencies. A reviewer or a checked translation establishes
  whether the statement is the one described by the catalog.

## Publication and maintenance

NIST can keep the reviewed mapping data under version control and render the links
when building a DLMF release. Mathlib and TauCeti maintain their definitions, proofs,
and conventions. The catalog can accept links from either library, each pinned
to the revision reviewed for that mapping. Lean verification can run upstream or
in a separate validation job.

The pilot uses curated mappings. Future `@[dlmf ...]` tags in the Lean code can generate
backlinks in the library documentation and supply proposed catalog updates. A tag
identifies the DLMF entry. Review supplies the scope and convention notes. Literature
Links provides an interchange format for representing correspondences between
published text and Lean declarations.
[Literature Links specification](https://github.com/mathlib-initiative/literature-links/blob/main/docs/spec.md)

On refresh, check that declarations still exist at their recorded revisions and review
any change of statement, convention, or corrected DLMF text before carrying a mapping
forward. Keep the public panel focused on declaration links and the qualifications a
reader needs to use them.
