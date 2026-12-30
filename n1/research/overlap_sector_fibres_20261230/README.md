# Polynomial fibres, the diagonal algebra and standard probability coordinates

Adjoint overlap, D12, [task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proofs and verification.
The [GoT language](../gap_of_theory_20261227/README.md) is by Hope7Happiness and Claude Opus 5.6.
See [Sectors, Theorem 3](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L95-L126)
and the [compact spectrum construction](../overlap_sector_spectrum_20261230/README.md).

## The two realizations

For a unit vacuum, [Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean) and
[Graded](../overlap_mixed_abelian_20261230/AmLocality.lean), the preceding theorem
supplies a compact spectrum $X$, a probability $\mu$ and an isometric star
isomorphism $g:S\to C(X,\mathbb C)$ for the full weak commutant $S$.

* [SectorIntegral.total](GnGlobalEnd.lean) uses a projection onto the translation-invariant
  vectors and the [stated readout](GnTotalClaim.lean). It constructs, **at every point**,
  a normalized positive state, its [cyclic Hilbert space and closable polynomial
  operators](GNS.md), and one [unitary from the section completion](SECTIONS.md) onto
  the entire original Hilbert space. The integral of the fibre inner products is the
  original inner product. Continuous multipliers act pointwise and intertwine with $S$.
* [SectorLInfinity.from_model](LiEnd.lean) identifies the [entire diagonal algebra](DIAGONAL.md)
  with $L^\infty(\mu)$. The event projections are strongly countably additive on every
  vector. A positive-mass singleton gives a minimal central projection and a
  [unique invariant line](ATOMS.md) in its summand.
* [BorelCoordinates.standard](BcrEnd.lean) additionally uses a field energy
  bound and finite-dimensional layers exhausting the labels. These imply
  [Hilbert separability](SEPARABLE.md). It constructs continuous coordinates
  $\pi:X\to\mathbb C^{\mathbb N}$ with compact image carrying a standard Borel
  probability $\nu$. [Every measurable event](SdClaim.lean) is a pullback modulo
  null sets. Pullback gives a unitary on scalar $L^2$. In these coordinates
  [multiplication on the invariant subspace and the unique isometric identification
  of $L^\infty(\nu)$ with $S$](BcrClaim.lean) use the same measure.
  A [variant](SdSigned.lean) retains a given sign-changing function and an
  order-dividing-four measure-preserving symmetry by including four orbit blocks.

The section completion lives over the compact spectrum. The standard coordinates
identify the scalar measure algebra. We still need a common measurable family
over the standard base, disintegration of the unbounded fields and charges,
and almost-everywhere purity. The physical construction of the continuum inputs
also remains open. No change to any score, regulator or mass range.

## Replay

Run from this directory with Lean 4.19.0 and the pinned libraries of the
[gap verifier](../gap_of_theory_20261227/verify.py).

~~~sh
python3 -I -B -W error fibres.py --sources-only
python3 -I -B -W error fibres.py --jobs 8
~~~

The [verifier](fibres.py) also accepts `--lean`, repeated `--library` arguments
and `--replay-only DIR` for supplied objects. The [table](declarations.tsv)
lists 166 theorems, 79 definitions, four structures and one abbreviation in
100 new modules. The new modules compiled at trust level zero. Separate dependency
traversal found only `propext`, `Classical.choice` and `Quot.sound`, with no
dependency on `GoT.SYM` for the 32 new endpoints. We replayed the matched objects
jointly with the prior chain. The kernel accepted 2,964 project modules,
10,908 including libraries, 77,845 constants and 2,093 extension checks.
The 121 statement and support modules rebuilt apart with identical object bytes.
The kernel client SHA-256 is
`8027dd62aaed219e2245dbc920bd58ef3db7b2b8b979efc660da988a0ef2cd3c`.
