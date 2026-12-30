# Which energy laws can a single vector realize?

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
The theory and mass gap implication are those of
[Hope7Happiness and Claude Opus 5.6](../gap_of_theory_20261227/README.md).

[GoT.Realization.full](RealEnd.lean) proves [Exact](RealExact.lean).
It includes [the original energy support and Weyl result](../lean_h1_full_energy_support_20261230/EnergyExact.lean)
and characterizes **every** law realized in the original representation.

Let $T$ satisfy [GoT.SYM](../gap_of_theory_20261227/GoT/Defs.lean). Let $e>0$
be the greatest positive threshold allowed by its translation spectrum, whose
existence is part of the inherited conclusion. Put
$\rho_e = \delta_0 + \mathrm{Leb}|_{(e,\infty)}$.
An [energy law](../lean_h1_full_energy_support_20261230/EnergyClaim.lean)
is the positive measure with Fourier transform given by the diagonal time
translation matrix element, with the inherited sign.

* [Attainable](RealClaim.lean). A positive Borel measure $\nu$ is the law of a
  vector of $T.H$ if and only if it is finite and $\nu \ll \rho_e$.
* [Smooth and SmoothLaw](RealSmoothClaim.lean). For a vector with law $\nu$,
  membership in $T.U.\mathrm{smooth}$ is equivalent to bounded partial sums
  of $\sum_j (1+j)^{2p}\nu(B_j)$ for each integer $p\ge0$, where
  $B_0=(-\infty,1]$ and $B_j=(j,j+1]$ for $j>0$. These bounds together with
  finiteness and absolute continuity characterize laws of smooth vectors.
* [Faithful](RealSmoothClaim.lean). There exists **one smooth vector**
  detecting every Borel set of positive $\rho_e$ measure. The same vector
  works for all sets, including the singleton at zero.

## Proof and source correspondence

| Step | Lean proof |
| --- | --- |
| The [common null sets](../lean_h1_full_energy_support_20261230/EnergyActive.lean) of all energy laws | [Calibration](RealCalibration.lean) identifies any admissible greatest threshold with the original one. [Reference](RealReference.lean) rewrites the null sets. |
| Local realization inside every set of positive target measure | [Carrier](RealCarrier.lean) and [Piece](RealPiece.lean) find a positive subset where the target is absolutely continuous with respect to one vector law. [Bounded](RealBounded.lean) cuts down to a bounded density. [Density](RealDensity.lean) applies its square root by the given joint functional calculus. |
| Countably many disjoint pieces with full target measure | [Maximal](RealMaximal.lean), [Packing](RealPacking.lean) and [Pieces](RealPieces.lean). Finiteness makes the positive disjoint family countable, without assuming a countable basis of vectors. |
| A single vector | [Series](RealSeries.lean) sums the orthogonal family. [Coordinate](RealCoordinate.lean) recovers each summand and excludes leakage. [Join](RealJoin.lean) proves equality on all Borel sets. [Attain](RealAttain.lean) transfers the result to the characteristic function definition. |
| Smooth domain | [Moments](RealMoments.lean) identifies the norms of the original [unit energy bands](../mass_gap_formal_20261227/XuGap/SpectralBands.lean) and applies [smooth_iff](../mass_gap_formal_20261227/XuGap/SmoothDomain.lean). [Smooth](RealSmooth.lean) handles both directions. |
| One smooth detecting vector | [Finite](RealFinite.lean) gives a finite equivalent measure. Realize it first, then apply [Euclidean time](../mass_gap_formal_20261227/XuGap/BufferedState.lean). [Buffer](RealBuffer.lean) proves injectivity using bounded inverses on cuts and commutation with every energy window. [Faithful](RealFaithful.lean) concludes. |

This is a conditional spectral theorem. No physical instance of SYM is
constructed here. The detecting vector need not be a prescribed field
applied to the vacuum or a cyclic vector. No spectral multiplicity, numerical
gap size or exclusion of atoms of **invariant mass** follows.

## Verification

Use Lean 4.19.0 and the library roots of the original gap verification.
From this directory run

```sh
python3 -I -B -W error realize.py --sources-only
python3 -I -B -W error realize.py --jobs 8
```

`--lean` selects the executable and repeated `--library` options select
library roots. Use `--replay-only DIR` with matching sources and objects.
Both kernel modes independently rebuild eight statement modules, compare
their bytes and check all five new conclusion types. The inherited message
about two statements refers to the initial pair.

The recorded run reused checked objects. Fresh kernel replay covered
2,204 project modules, 10,148 modules including libraries, 71,556 constants
and 130 extension declarations. The [55 new names](declarations.tsv)
in 26 modules comprise 43 theorems and 12 definitions. Only
`propext`, `Classical.choice` and `Quot.sound` occurred. Kernel client SHA-256
`8df15930bf9ecf25254407c0fac66482c24bf41c836d073a894c8dedfb07a532`.

A separate traversal of types and proof bodies found 13,697 project
declarations in 1,525 modules under `full`. The measure decomposition
`partition` uses 142 in 22 modules and the orthogonal gluing lemma `join`
uses 143 in 20. Neither of those two lemmas depends on `GoT.SYM`.
