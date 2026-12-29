# Finite coefficient bounds for the physical annular readings

This is a conditional H1 B1/B7 calculation for the adjoint overlap route.
The entry point is `XuGap.AnnularTransfer.verified : Target` in
[AnnularEndpoint.lean](AnnularEndpoint.lean). Its
[statement](AnnularStatement.lean) imports only the upstream interfaces.
It specializes both implications to `actualFaithfulPointMultiplet` for the
given sector, operator labels and anchors.

## Source and scope

The [slab partner argument](../mass_gap_actual_original_angular_primitive_unit_20261229/H1-B1-original-slab-annular-partner-fit-dec29.md)
uses a fixed shape. For each central label, shape and inserted label, assume a finite
list of vectors and coefficient sequences. At every site the norm of the residual
is eventually at most \(B_i s_n\), where \(B_i\ge 0\). The vectors and sequences
are chosen **before** the site. The constant and starting index may depend on the
site. The first implication gives the upstream `partnerFit` as \(s_n\to0\),
using `partner_estimate` on the same Cartan reading and its weighted pair.

For the [physical profile argument, lines 8–26 and 46–102](../mass_gap_actual_original_angular_primitive_unit_20261229/H1-B1-B7-original-physical-radius-family-whole-profile-fit-dec29.md),
assume this bound on every integer Laurent seed, including negative powers. The
second implication gives a finite-dimensional subspace and a single sequence
in that subspace for each whole profile and pair of labels. The residual tends
to zero at every site. The profile is in the original algebraic `familySpace`.
The statement expands the reading at radius index \(n\) literally as
`annularMeasurement A₀ s O (h.val n) v n i`. The four-dimensional Jacobian is
already in this reading. No additional factor is applied. Both implications use
the formulas of the historical drafts without importing either draft or relying
on the extra reference-reading module named in the family draft.

The missing physical step is the construction and bound of the coefficients
for the actual interacting observables. There is no common truncation over
all profiles, no estimate uniform in sites, and no assertion here of a physical
model, spectral gap, Wilson comparison or score change.

## Proof map

| Modules | Conclusion |
| --- | --- |
| [AnnularFit](AnnularFit.lean), [AnnularClosure](AnnularClosure.lean) | Finite labels give a finite-dimensional approximant by taking their span. A finite basis gives the converse with the same residual. Addition and eventually bounded scalar multiplication preserve the bound. |
| [AnnularFamily](AnnularFamily.lean), [AnnularSeed](AnnularSeed.lean) | `seed_read` places the monomial at the measurement radius. `seed_iff` identifies the seed and entire finite-span bounds at order \(s_n\), before taking a limit. |
| [AnnularSuperpose](AnnularSuperpose.lean) | `variable_sum` allows any fixed finite sum with eventually bounded coefficients depending on \(n\), even if the result lies outside the Laurent span. |
| [AnnularSparse](AnnularSparse.lean) | If every \(s_n>0\) and \(s_n\to0\), for each requested \(k\) it suffices to supply the estimate at some \(j\le k\). Multiplication by \(s_n^{k-j}\) is eventually bounded. The exponent may depend on the shape and labels. |
| [AnnularPartner](AnnularPartner.lean), [AnnularSeedPartner](AnnularSeedPartner.lean) | Power zero gives the fixed-shape hypotheses. The two statements in `TwoFits` themselves require only convergence of the radii to zero. |
| [AnnularOriginal](AnnularOriginal.lean), [AnnularConclusion](AnnularConclusion.lean), [AnnularEndpoint](AnnularEndpoint.lean) | Generic and faithful specializations. `actual` packages both conclusions with the sparse positive-radius hypothesis. `verified` keeps the two original hypotheses separate. |

## Verification

Use Lean 4.19.0 and the library roots of the pinned
[original replay](../gap_of_theory_20261227/README.md). From this directory run

```sh
python3 -I -B -W error annular.py --sources-only
python3 -I -B -W error annular.py --jobs 8
```

Use `--lean` for a compiler path and repeat `--library` for library roots.
`--sources-only` checks the input pins, closure and [declaration list](declarations.tsv).
`--replay-only DIR` reuses a directory of matching sources and objects. It
recompiles the statement apart and runs a fresh kernel check. The ordinary
build also compiles every proof file.

The recorded replay used hash-checked objects for 1,531 upstream modules and
12 new modules (22 theorems, 14 definitions and one abbreviation). It checked
the declaration owners and kinds, the conclusion type and the kernel closure
of the 37 named declarations. The run covered 5,434 modules including libraries
and 41,163 constants. The only axioms were `propext`, `Classical.choice` and
`Quot.sound`. Kernel client SHA-256
`b3d35eb67f4082f9a9318009b4e6d21666c9d2c4b0d91cedaaddac6142501404`.
