# The ground-space square before central selection

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · U06, U10, U11, U13 and U15–U18 · 29 December 2026 UTC. Li Botao, operator. OpenAI Codex GPT-6 /root, author.
The [input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e4460fa75db88abf9ae7c7f1cdd942749892b1f3)
contains [CommonRing](../CommonRing/README.md) and its attribution for
the curl and chiral ring arguments. The target remains the fitted massless
adjoint SU(2) half-overlap with four antiperiodic spin axes, periodic links,
the full physical sources and the signed denominator. The application to
[Kai Xu v2](https://arxiv.org/abs/2612.20720v2) is conditional.

## 1. The product

For the original energy projection $E=\texttt{J.cut 0}$, bounded chiral
insertions $X,Y$, a bounded spectral symbol $a$ and $Ev=v$,
[GroundProduct](GroundProduct.lean) proves
$$
 E X\,\texttt{J.read}(a)Yv=a(0)E X E Yv .
$$
In the matrix entry against $u$, the left vector $X^*Eu$ kills the
barred charge images and $Yv$ kills the unbarred images in the dual
pairing. [GroundRead](GroundRead.lean) cuts both vectors at integer
energies, uses the translation generators and the charge algebra on
the smooth domain, and takes the strong limit. Equality of translation
matrix entries determines the bounded spectral readings. The ground
space need not be one-dimensional in this step.

[PhysicalPair](PhysicalPair.lean) requires the common flux frame,
translation derivatives, linear point readings, heat realization of the
fields and the primary heat Ward rows. [FluxGraph](FluxGraph.lean) passes
from word pairs to smooth vectors. [FluxSquare](FluxSquare.lean) applies
the product to the two positive heat times of each separated scalar pair.
The inner and outer symbols must have value one at zero. The compressed
result is independent of both times and both symbols.

For each of the fixed rotations in [FixedTurns](FixedTurns.lean),
[SeparatedPrice](SeparatedPrice.lean) requires the empty, single and
pair readings on a total set of words and an eventual bound on the
distance of the pair to the span of the vacuum and the single insertions.
The coefficients of the approximants need no bound. The common expansion
of [RawPair](../CommonRing/RawPair.lean) gives convergence of the
subtracted remainder against the words. [WeakRemainder](WeakRemainder.lean)
extends it to every vector by finite dimensionality and density. Exact
variations vanish after ground projection. The fixed readings determine
the rotational mean. Thus for the original vacuum $\Omega$, the scalar
heat matrix $M$ at time one and the common coefficient $\xi$,
$$
 E M E M\Omega=\xi\Omega .
$$
This vector identity replaces the selected-vacuum sample premise
of [SelectedGap](../CommonRing/SelectedGap.lean). Its proof uses the
original pair realization and remainder bound above.

## 2. The same component

[BasisSquare](BasisSquare.lean) transports the identity and the ground
projection by the same countable spectral readings. [PhysicalCatalogue](PhysicalCatalogue.lean)
requires the central simplicity and density conditions, translation
covariance, the original Poincaré action, central regularizers, test
approximation and finite expansions in countably many labels.
[PhysicalSeed](PhysicalSeed.lean) includes the grading and both charge
families. [MeasuredSector](MeasuredSector.lean) uses both primary heat
Ward rows, including the conjugate row. The selected fields, vacuum,
charge columns, grading, label action and spacetime transformations are
identified on one common set of full central measure. Origin entries
are linear. Joint detection of labels is still a separate test.

[FreeSlabData](FreeSlabData.lean) assumes a free Fock comparison with its
mass, translation, kernel and word identities. It selects a bump giving a
positive two-word limit and a four-word limit tending to its square.
For every allowed bump the physical observations must compare with the
free words for that bump and the same interval parameter. The hypothesis
does not construct the physical profile from the bump.
[ObservedSlabs](ObservedSlabs.lean) uses the positive support margin
and the original odd heat matrix. [SlabObservations](SlabObservations.lean)
requires the physical word identities and the stated vanishing errors,
first at each fixed integer separation. The free large-separation limit
is taken afterwards.

For the resulting component scalar $\langle\varphi\rangle$ and the
auxiliary marked estimates of [MarkedHistory](../CommonRing/MarkedHistory.lean),
[free_sector](FreeSector.lean) gives almost everywhere
$$
 \langle\varphi\rangle^2=\xi,\qquad
 0<\texttt{N.margin}\le\operatorname{Re}\xi
 \le (\operatorname{Re}\langle\varphi\rangle)^2 .
$$
This fixes no choice of sign. The marked comparison retains its own
normalization.

## 3. Remaining physical inputs

[SectorTests](SectorTests.lean) is universally quantified. It supplies
both original odd windows, the D6 estimate and a positive spectral
threshold **if** the label tests, Ward identification, current shell
and entries, scalar reference including angular measurements, common
unit, comparison columns and [wordStress](../CommonRing/WordStress.lean)
hold on that component. It does not assert their joint existence.
The carrier, Ward conclusions and scalar square above do not require
these additional tests. The physical realization of the original
flux, common expansion, bounded distance, central and slab data,
marked comparison and final tests on one lattice sequence remains open.
No uniform gap across components or score change follows.

## 4. Reproduction

Use a full checkout including the historical D4 revision
`89caeff8a0edae4f752cef3e6a947e020567005c`. Use Lean 4.19.0
commit `6caaee842e94` and only the built libraries of the
[pinned dependencies](../../mass_gap_formal_20261227/lake-manifest.json)
on `LEAN_PATH`. From the repository root choose an unused output path.

```sh
python3 -I -B -W error n1/research/overlap_adjoint_20261205/PhysicalSelection/verify.py \
  --out "$scratch/physical" --jobs 2
```

The [driver](verify.py) authenticates the 2,477-module CommonRing plan,
407 additional [source records](supplement.json) and the import closure
through `PhysicalSelection.FreeSector`. The 42 local files bring the
plan to 2,926 modules and 10,140 reports. The SHA-256 of `inputs.json`
is `1a3d8dbf126fda5146d72f41f07ac4df882d763390c3f106e63cdcde02f74567`.
The option `--sources-only` stops there. The full run uses
`lean -j1 --trust=0`. The driver authenticates the entire diagnostic
of `XuGap.ActualFarGridScalarLimit` before stripping its one informational
suggestion. Require `audit.json`, `verified.json` and `single.json`,
including 103 repeated local reports through the single import. Only
`propext`, `Classical.choice` and `Quot.sound` are permitted. The Lean
distribution and external packages remain trusted.
