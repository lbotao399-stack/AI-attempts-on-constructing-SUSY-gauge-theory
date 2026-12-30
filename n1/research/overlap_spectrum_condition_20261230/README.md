# The forward spectrum condition from the mixed charge algebra

[SUSYCone.spectrum](ConeDerive.lean) establishes the exact
[SYM.spectrum clause](../gap_of_theory_20261227/GoT/Defs.lean#L422-L427)
corresponding to [Sectors, Theorem 3(a)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L93-L111).
For an arbitrary GoT theory the only extra hypotheses of this result are
[positive normalization, the adjoint pairing and the mixed bracket](ConeClaim.lean),
verbatim from the [original charge conventions](../gap_of_theory_20261227/GoT/Defs.lean#L483-L491).
In particular the dotted charge has the minus sign of that frame.

## Proof

1. For a smooth vector take the four real expectations of the generators.
   The [mixed bracket](ConeIdentity.lean) makes the Pauli matrix of this
   four-vector times the positive normalization a sum of a Gram matrix
   and a transposed Gram matrix. [Positivity](ConeGram.lean) gives the
   [trace and determinant bounds](ConeFuture.lean) for membership in the
   closed forward cone. This step concerns numerical expectations.
2. [SUSYCone.support](ConeSupport.lean) works for **any** closed set
   containing the expectations of all smooth unit vectors. It concludes
   [SpectrumIn](../gap_of_theory_20261227/GoT/Defs.lean#L210-L223), in the
   original sense of vanishing Schwartz translation multipliers. The
   [global multiplier bound](ConeSymbol.lean) uses support in the whole
   space, which follows by Fourier injectivity. No cone support is used.
3. A nonzero output of a compact symbol inside a ball of radius `r`
   produces a [smooth unit vector](ConeCell.lean) fixed by a cutoff
   equal to one on that symbol. The multiplier bound controls each
   generator minus the corresponding center coordinate on that vector
   by `r`. Its numerical mean is within `3r` of the center. Taking
   small enough balls off the closed set and applying a compact partition
   proves the vanishing there. [Truncation](ConeTail.lean) and
   [extension](ConeExtend.lean) remove the compactness restriction.

## Remaining construction inputs

[Restoration](ConeSupply.lean) combines this implication with the
[odd locality proof](../overlap_odd_locality_20261230/README.md).
It uses 47 original fields (15 seed, 9 current and 23 [outer](ConeReduced.lean))
and the same single-field localized Ward input. The [endpoints](ConeEnd.lean)
are the original conditional gap and the sharp threshold. Realizing
the charges with this domain, adjoint and normalization in a physical
sector remains an input. This result neither constructs the lattice
limit nor assumes an isolated positive energy.

## Reproduction


Use Lean 4.19.0 with the library roots of the original mass gap verification.
In this directory run

```sh
python3 -I -B -W error spectrum.py --sources-only
python3 -I -B -W error spectrum.py --jobs 8
```

`--lean` selects the executable and repeated `--library` options select
library roots. The second command builds the project closure. For previously
built matching objects use `--replay-only DIR`. Both kernel modes rebuild
25 statement modules separately, compare their bytes and check the inherited
targets and five new theorem types. The original progress message about two
statements refers to the initial pair only.

The recorded run reused checked objects. A fresh Lean kernel checked
2,328 project modules, 10,272 modules including libraries, 72,927 constants
and 475 extension declarations. The [41 new names](declarations.tsv)
in 20 modules comprise 31 theorems, 8 definitions and two structures.
Only `propext`, `Classical.choice` and `Quot.sound` occurred.
The kernel client SHA-256 was
`8b47f6cdb255b9c163554cdb6f8b12fe4449480497a4407f0e9126b60fc34a23`.

A separate walk of types and proof bodies counted 357 project declarations
in 31 modules under `spectrum` and 331 in 24 modules under `support`.
The former uses exactly the three charge projections above. The latter
uses none. Neither depends on `GoT.SYM` or `OneWard`.
