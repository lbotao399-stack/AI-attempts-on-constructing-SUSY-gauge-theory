# Independent analytic and publication-scope review

2 December 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/publication_audit`.
Artifact and executable audit: a separately delegated instance of the
same system, `/root/publication_audit/bindings`. Neither instance
authored the three primary proofs or the root review's open-exterior
strengthening. This is internal AI review, not external human review
or formal verification.

## Decision and scope

**Accept the additional open-exterior observation and the frozen
primary packet's artifact consistency at the stated bounded scope.**
The actual Wilson negative Ward numerator remains unproved. No
milestone, map revision, or score increase is approved.

The research parent is
`175d1825003cf957dd692fd52cec038b13e402d8`; the current-main input is
`496b64b7c802cf87e13431a8b22630ea45a352a2`. I independently reconstructed
the complete parent Git tree from its 2,900 non-tree entries and
obtained root tree `b033d075951c5c097b77f2b07b60ded4e5d1bd6d`.
This review precedes the final README, generated index and publication
validation record. Their final preservation check is a separate
integration operation; it is not silently certified here.

## Independent check of the open-exterior strengthening

I read the complete frozen `heavy_admissible_independent_review.md`,
SHA-256 `013f90fb6398b818459bda72bd675e1bbacf89fc8e39ae04bd88ad595ecdf659`.
Its extra observation is correct with every fixed exterior link in
the specified open neighborhood, not only the eighteen incident
exterior links when proving the full-operator gap.

Each of the six original plaquettes contains the selected link once
and three exterior unitary factors. The product telescoping identity
bounds the holonomy change by the sum of the three factor changes.
Taking an inverse preserves the operator distance. Thus exterior
perturbations smaller than `1/1000` change each incident plaquette
by at most `3/1000`, with the selected link still arbitrary.

For the unperturbed central exterior, the two possible chords satisfy

\[
\|I-U\|^2+\|I+U\|^2=4,
\qquad
\max\{\|I-U\|,\|I+U\|\}\ge\sqrt2.
\]

The inverse and conjugate forms of the negative-side plaquette have
the same chord. Therefore all allowed selected-link values satisfy

\[
\max_{p\ni e}\|I-U_p\|
\ge\sqrt2-\frac3{1000}
>\frac{997}{1000}>\frac1{240}.
\]

At selected link `I`, the central reference has identity adjoint
links, including where a fundamental exterior link is `-I`. The
fundamental-to-adjoint estimate gives a hop perturbation at most
`2/1000`. Within each Wilson direction the two spin projectors are
orthogonal and commute with the color/position shifts. Their paired
error consequently has norm at most `2/1000`, not twice that bound.
Summing four directions gives `8/1000`.

The flat shifts commute, including the original flat antiperiodic
temporal seam. The mass-minus-one square is bounded below by the
identity. Moving the full scalar mass by one half gives a free
singular floor of one half. The full perturbed matrix hence satisfies

\[
\sigma_{\min}(D_W(-1/2))
\ge\frac12-\frac8{1000}
=\frac{123}{250}>0.
\]

This proves a nonzero Pfaffian at the selected identity. Continuity
provides an open set of selected-link values with nonzero absolute
Pfaffian; the conditional normalizer is strictly positive. The
exterior neighborhood has positive product Haar measure at every
finite cutoff. Its absolute-Pfaffian marginal also has positive
weight, because its conditional normalizer is positive and the
Wilson weight is strictly positive at every finite stiffness.

Throughout this neighborhood the event that at least one incident
plaquette exceeds `1/240` has conditional probability one. Thus the
failure of an exterior-uniform conditional tail is not confined to
a Haar-null boundary assignment. The unconditional weight of this
neighborhood may depend strongly on stiffness and volume; no bound
on that weight is supplied. The argument does not disprove an
unconditional rarity theorem, the actual signed-current comparison,
or the negative Ward endpoint.

## Frozen artifacts, sources and replays

The audit lane checked all nine artifact hashes recorded in the
primary receipts and all eleven bindings recorded in the temporal
and Gaussian reviews. The cleaned temporal source manifest is
correctly bound by its explicit publication addendum,
`55a98085f7e7aaf563b3e7bb2cede859f7c887de501ef87940ebbbe789b73a9a`;
the old table entry is explicitly superseded, not an unresolved
hash mismatch. I additionally checked all four artifact hashes in
the frozen root heavy review.

The eleven source-manifest entries represent ten distinct Git
blobs. Their complete cached bytes match the declared Git object
hashes, and the supplied byte counts and SHA-256 digests match.
The independent Gaussian author replay is byte-identical to the
author receipt. No mismatches were found.

The bindings lane independently executed the staged programs:

| Checker | Observed result |
|---|---|
| `verify_general_negative_mass_temporal_obstruction.py` | PASS, 19 exact assertions |
| `verify_gaussian_slice_source_comparison.py` with its four-source cache | PASS, 191 exact assertions |
| `independent_gaussian_cubic_review.py` | PASS, 87 exact assertions |
| `verify_heavy_admissible_supplier.py` with the two pinned donor files | PASS, 70 exact checks |

The auxiliary Gaussian proof retains its full sixteen-state
transfer, six elementary rows, both cubic derivative terms, both
thermal arcs and common ordinary partition. It is explicitly an
auxiliary-model obstruction, not a realization of the original
Wilson theory. The all-period ratio is proved spectrally; the three
sampled periods are finite checks of that calculation.

## Reproduction prerequisites and scientific boundary

SymPy is required by the temporal checker and the independent
Gaussian reconstruction. The primary Gaussian checker uses the
standard library; its optional source-cache check raises the count
from 187 to 191. The heavy checker also uses the standard library,
but requires the exact `Gap.lean` and `Frame.lean` files through
`--source-dir` or an adjacent `sources/` directory. Those donor
files are not part of this publication. Their immutable source
locations and hashes are in `heavy_admissible_sources.json`.
The final README must state that prerequisite. No staged verifier
embeds an author `/workspace` path.

The accepted science consists of the heavy good-event supplier and
the precise failure of proposed shortcuts. The source-weighted
bad-event estimate, signed normalization and complete original
changed-current comparison remain independent missing inputs.
The canonical map remains 1.5.0 with Wilson score
`1012/25 = 40.48`; new accepted credit is zero. Successful replays,
new file counts and publishing this packet do not add points.

## Concurrency-preservation addendum

2 December 2026, America/Los_Angeles. Signed by OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/publication_audit`; internal AI review.

The original review above and its frozen mathematical findings remain
valid. Its original parent and integration result are historical inputs,
not a claim that the branch still has that parent. Before the branch
update, concurrent commit
`8eb2c4806fa88fcea59b0bd29d91ccf4a3a1d900` landed as a child of
`175d1825003cf957dd692fd52cec038b13e402d8`, with root tree
`28a988cb428ee791ea6459437a8630db4c2f419c`. The coordinator reports that
the stale branch update was rejected and no forced update was made.

The new parent adds seven files under `changed_source_transport/`,
appends its own README section, and changes the existing index count
from 64 to 71. The delegated artifact-audit lane independently
reconstructed both root trees: 2,900 leaves become 2,907, with 2,898
unchanged leaves, only README and INDEX modified, and no deletions.
Its README records distinct internal mathematical and
source review by `/root/score_audit`, whose review is pinned as Git
blob `204e45bac88506cb3ac9ea6895153f794c7cc6f9`. I read the complete
concurrent proof and README; the proof bytes match Git blob
`748db1fcbefeb34634bb71583590514ca73637b7`.

That contribution concerns the actual two-incident density derivative:
an inverse-arc conjugation obstruction on the full fixed-gauge fermion
space, together with a bounded logarithmic derivative. Its stated
scope retains the distinction between that density calculation and the
gauge-integrated, physically projected source estimate. It does not
supply the missing negative Ward endpoint or new score credit. This
addendum preserves the separately reviewed contribution; it does not
claim a new execution of its verifier or replace its independent review.

The publication must now use the concurrent commit as its parent,
preserve all seven concurrent file objects, retain the concurrent
README as an exact byte prefix, and add only our twenty new files and
the corresponding README/index changes. The expected workstream count
is consequently 91. The canonical score and every scoring or criteria
file remain unchanged. The earlier candidate tree
`1c116b4aef8b6d895cfb8f7596c57de5b7ed72e6` is not the rebased target.
Final payload, full-tree and validation bindings for the rebased target
require a separate integrity receipt after that target is frozen.

