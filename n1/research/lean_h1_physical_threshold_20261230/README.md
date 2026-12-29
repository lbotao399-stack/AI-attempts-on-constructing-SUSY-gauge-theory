# Sharp energy threshold for a theory satisfying SYM

Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proofs and checks.
This extends the [theory implication](../gap_of_theory_20261227/README.md) and the
[Euclidean criterion](../lean_h1_euclidean_gap_20261230/README.md) on the same Hilbert space.

## Result

[TheoryClaim.lean](TheoryClaim.lean) imports only [GoT.Defs](../gap_of_theory_20261227/GoT/Defs.lean).
[TheoryConclusion.lean](TheoryConclusion.lean) proves `GoT.Physical.sharp : GoT.Physical.Sharp`.
For every `T` satisfying `SYM T`, let $e$ be the infimum of the expectations of $H=P_0$
on unit smooth vectors orthogonal to the vacuum.

* The infimum is finite and positive. For every $d>0$, the **original**
  `T.U.SpectrumIn (gapped d)` holds exactly when $d\le e$. The Hamiltonian
  inequality on the smooth vacuum complement holds for precisely the real $d\le e$.
* No nonzero smooth vector in the complement attains equality at $e$.
  Every normalized minimizing sequence there converges weakly to zero in the whole Hilbert space.
* There is an orthonormal sequence $v_n$ in that domain with
  $\|(H-e)v_n\|\to0$. In particular this is a statement about the residual in norm.
  It neither asserts nor excludes a sharp invariant-mass hyperboloid.

[TheoryReadout.lean](TheoryReadout.lean) relates this intrinsic number to any model of the same
theory. It equals $-\log\|D\|$, with $D$ the unit-time buffer minus its full zero-energy
projection. A dense set of vectors selected from the spectral resolution recovers the same
number by decreasing effective masses, strictly greater than $e$ at each finite step.
No particular local probe is assumed to belong to that set.

## Source and proof map

| Earlier input or question | Lean location and step |
| --- | --- |
| [GapOfTheory](../gap_of_theory_20261227/GapOfTheory.lean), model construction of Hope7Happiness and Claude Opus 5.6 | [model_exists](TheoryModel.lean) factors out that part of the proof. It introduces no model parameter in the final statement. |
| Could the reduced step vanish? | [excited](TheoryExcited.lean) would then put every smooth vector in the vacuum line. The charge variation and field injectivity would give $F=0$, contradicting `F_ne`. |
| [MassGap](../gap_of_theory_20261227/GoT/Defs.lean#L582), both clauses at the **same** rate | [floor_of_flat](TheoryFloor.lean), [floor_iff_word](TheoryCut.lean), [spectrum_of_word](TheorySupport.lean), [support_of_spectrum](TheoryRecover.lean) and [spectrum_iff_floor](TheorySpectrum.lean). The return direction reads the original test-function spectrum condition. |
| [ProbeOutput](../lean_h1_euclidean_gap_20261230/ProbeOutput.lean), endpoint and zero projection | [best_floor](TheoryOptimal.lean) and [calibrated](TheoryCanonical.lean) give the greatest rates. [trial](TheoryTrial.lean) and [open_floor](TheoryStrict.lean) identify the infimum without a minimizing vector. |
| Loss above an energy cut $d>e$ | [tail_estimate](TheoryTail.lean) bounds $(d-e)\|(1-P_{\le d})v\|^2$ by the energy excess. [tail_zero](TheoryNarrow.lean), [cut_from_above](TheoryBand.lean) and [weak_zero](TheoryWeak.lean) take the two limits separately. |
| Approximate energy eigenvectors | [shell](TheoryShell.lean), [shells](TheorySequence.lean), [residual](TheoryResidual.lean) and [weyl](TheoryWeyl.lean) use disjoint spectral intervals shrinking to the endpoint. |

The [full declaration list](declarations.tsv) covers 39 theorems and 6 definitions
in 22 files. The transitive terms of both `GoT.gapOfTheory` and `GoT.Physical.sharp` reference
56 of the 59 `SYM` projections. The three absent names are `J_dim`, `Θ_dim` and
`Θ_conserved`. This is a syntactic observation. The statements retain the full structure.

## Physical assumptions

The [source comparison](../gap_of_theory_20261227/NOTES.md) and the
[conditional scope](../gap_of_theory_20261227/README.md#scope) apply in full.
One still needs a realization of all the laws for the same theory and vacuum,
including `stress_charge` for all fields, the short-distance expansion, the ring
relation and a nonzero `condensate` in that sector. The implication supplies neither
this realization nor the U1 transfer from the lattice. No assessment change.

## Reproduction

Use Python 3.10 or later, Lean 4.19.0 and the built Lake dependencies of
[the formal project](../mass_gap_formal_20261227). In this directory run

~~~sh
python3 -I -B -W error threshold.py --sources-only
python3 -I -B -W error threshold.py --jobs 8
~~~

The first command checks the source closure only. The second builds the closure
in a temporary directory with `--trust=0` and runs the kernel check. Options
`--lean` and repeatable `--library` select the compiler and library roots.
With `--replay-only STAGE`, supply the corresponding sources and Lean objects
in module layout. This mode recompiles the three statement files separately
and compares their objects. It skips rebuilding the rest.

The verifier locks 2,133 external project files by a digest of the sorted module
names and source hashes. It extends the pinned [replay client](../gap_of_theory_20261227/Replay.lean)
in memory. It preserves the original conclusion check, checks the owner and kind of every
new declaration and the exact new conclusion type, and submits the dependency closure
to a fresh kernel. The inherited status line about two files refers to the original
pair. The replay list also includes `TheoryClaim`.

The recorded run used separately built and hash-checked objects in replay mode.
It checked 2,155 project modules, 10,099 modules including libraries and 71,364 constants
for both targets and the additional declarations. The only axioms reported were
`propext`, `Classical.choice`, and `Quot.sound`. The extended kernel client had SHA-256
`ce8b2f21c691dcfb293c67a6149d0cb171656415469be701e6de0fac1c367ce0`.
