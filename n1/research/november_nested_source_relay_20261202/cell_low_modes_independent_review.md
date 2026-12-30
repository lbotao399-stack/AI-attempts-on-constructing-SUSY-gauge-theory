# Independent review: native Neumann low modes and complete high-mode elimination

Human operator: Li Botao. Reviewer: OpenAI ChatGPT GPT-6 Astra Pro,
`/root/acceptance_audit`. Reviewed on 5 December 2026, Asia/Shanghai.
This is a distinct internal AI mathematical and scope review, not external
human refereeing or formal kernel verification. The reviewer independently
read the proof and antecedents and executed the author's exact replay.

## Bound artifacts and decision

| Artifact | SHA-256 |
|---|---|
| `cell_low_modes_and_exact_elimination.md` | `8dd7a2dfa08dcc28e1cabba48336e99a9e038ac4f1255fa65e656ba18aec8914` |
| `verify_cell_low_modes.py` | `4f5d1c0306a03db4179a3717a311bdad793b49153078d99ad2c81611ed919789` |
| `cell_low_modes_sources.json` | `7b6597f0a28731ff091d6baa7012408d4818b7b48434ef141af54870c71bae7c` |
| `cell_low_modes_independent_replay.json` | `e7397bfa7d397be29983effc645cfb351c65c47bca9915e468f85f2456ec714a` |

**Accepted at the stated pointwise deterministic scope.** Every native
cell has at most three color modes, hence twelve complete spin/color
modes, below the displayed inverse-square kinetic threshold. The unchanged
physical operator has a uniformly invertible high compression on every
compact field in the stated mass interval. Exact partial integration
retains the low Schur matrix, all original source rows, every generated
contact and the original coarse Gaussian. This does not control the
remaining low inverse, the original signed denominator or an integrated
multiscale iteration. No milestone or score change is justified.

## Antecedents and scientific distinction

The repository instructions and live coordination were read at main
`496b64b7c802cf87e13431a8b22630ea45a352a2`. This review changes no ownership.
The reviewer separately fetched and inspected the seven immutable
antecedents pinned in the companion manifest:

| Source | Git blob |
|---|---|
| PR293 native relay `README.md` | `5123b29c42d55406bdbaed9001a676c39039960d` |
| PR293 literal `verify_nested.js` | `63c3c072329ab3a94d690180b3282e41d8d476eb` |
| Stage30 `wilson/exact_blocking.md` | `e002bf79664cbee709479407f7ae9a9728935fc1` |
| Stage30 `wilson/fine/gap_and_locality.md` | `7c673e29fe984e0714495bbea9691dc089ea9be0` |
| PR196 `defect_island_elimination.md` | `f8f28496339f5be048bf1c91c59344aac76b5948` |
| PR291 `local_low_modes_and_gram.md` | `73c1f899391babd396821056b9358fcc63ab6b49` |
| November QCD `proof/YM/QCD/Grass/Schur.lean` | `d594e0c14a2ec012e747d3d4870b409f4f225ea2` |

The native average retains coefficient `b^-2`, contact `(1-b^-1)/2`,
the same ordered corner paths and pin `2 Q_b^dagger Q_b/(b-1)`. The
Neumann comparison deletes only bonds in a comparison quadratic form;
the physical Wilson stencil retains all crossing bonds and the original
time-antiperiodic seam.

PR196's covariant Dirichlet heat count, positive lift and exact retained
defect/source identities are properly credited. PR291's original singular
projection and local row-overlap estimate are distinct from this kinetic
Neumann count. The new supplier here is the explicit three-color count,
the actual native-average overlap criterion and the gapped compression
of the unmodified operator.

At QCD commit `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`,
`YM.QCD.Grass.push` permits arbitrary Dirac test elements and requires
invertibility only of the integrated block. The note correctly borrows
that source-preserving architecture while proving its Majorana inverse,
orientation and Pfaffian border separately. No Dirac-to-Majorana identity
or Lean verification is assumed.

## Heat count and the actual-average condition

For the color Laplacian, `8I-H` has nonnegative scalar diagonal blocks
and orthogonal off-diagonal transports. Every matrix walk is norm-bounded
by its scalar walk weight, including repetitions at a vertex. Summing
walks and then the absolutely convergent exponential gives the block
operator-norm comparison and the factor-three trace comparison. This
argument accommodates nonconstant boundary degrees and noncommuting
holonomies without a constant-degree assumption.

The scalar path eigenvectors satisfy both degree-one endpoint rows. Its
fourfold tensor sum supplies the stated four-dimensional heat trace.
At time `b^2`, the bound by `3/(1-e^-4)^4<7/2` follows from the displayed
sine inequality and the two exact rational certificates. Four eigenvalues
at or below `1/(8b^2)` would contribute at least `4e^-1/8>=7/2`.
Thus the endpoint is included and the color rank is at most three.
All four spin components are retained, so the full rank is at most twelve.

The condition on `P Q_b^dagger Q_b P` requires injectivity on the whole
low subspace. The coisometry gives the reverse triangle bound in (11).
Adding the high norm after weighted Cauchy--Schwarz yields precisely

`sigma^2/[16b^2(1+sigma^2)+(b-1)/2] >= sigma^2/(33b^2)`.

Empty low spaces satisfy the stronger high-kinetic estimate. The thin-line
witness has internal energy `4(b-1) sin^2(pi/b)/b^4`, so its high component
has squared norm less than `320/b^3`. Since its actual native average
vanishes, any overlap constant must satisfy (15). This excludes a
block-size-independent positive all-field overlap margin. It does not
by itself settle existence of a positive minimum at one fixed block size.

## High compression, orientation and complete source contact

Summing the internal comparison forms is bounded above by the full
Wilson difference form; omitted crossing terms are nonnegative even
with the physical seam. Therefore the high compression has real gap
`m+1/(16b^2)`. On `|m|<=1/(32b^2)` its inverse and adjoint inverse have
norm at most `32b^2`. This conclusion needs neither curvature nor an
overlap assumption.

The cell spectral projection is real and spin independent. Repeating a
real orthogonal site/color basis change on all four spins gives determinant
one and preserves the original charge form and gamma-five Hermiticity.
The low/high dimensions are multiples of four, so their regrouping creates
no orientation sign. The high homotopy to the identity remains accretive;
the normalized Pfaffian is continuous, nonzero and starts at one. Its
square is the real determinant, proving its positive orientation.
This positivity is not asserted for the remaining low Schur factor.

The Pfaffian border identity (19) has the correct signs: the retained
quadratic block contains `+A_hl^T A_hh^-1 A_hl`, the transformed source
row is `R_l-R_h A_hh^-1 A_hl`, and the source contact is
`+R_h A_hh^-1 R_h^T`. Only the gapped high inverse is used, so saturated
coefficients remain valid at a singular retained block. Even source-row
parity and zero-dimensional Pfaffian one are explicitly specified.

The inherited unitary charge form gives `||C_h^-1||=1` without a new
normalization. The conservative stencil norm `||L_b||<=14` and the high
inverse give source and contact prices `448b^2` and `32b^2` respectively.
When the original coarse couplings are treated as rows, the unmodified
bare coarse factor `exp[-chi_b^T C chi_b/(2c_b)]` and scalar
`c_b^(6V_b)` remain outside the contractions. The twelve original coarse
coordinates and at most twelve retained fine coordinates are an order
of integration of the same system, not new physical species.

## Independent replay and its limits

The reviewer executed the following command on the final checker and
seven-source manifest:

```sh
python3 -I -B verify_cell_low_modes.py --source-root /workspace/scratch/12455162c24c/rg-work/source_cache --json
```

All 1,204 counted exact assertions passed. They include 24 complete
oriented borders with regular, singular and negative retained blocks,
three empty-low borders, a saturated singular example whose value is
destroyed by dropping the high contact, three full-spin orientation
checks, exact constants and overlap fixtures, and all seven Git-blob
hashes. The uniformization fixtures use noncommuting rational orthogonal
transports on a three-site path and a nine-site square, through walk
power six. Their 630 block tests check a Frobenius bound and their 84
diagonal tests check the trace bound. These finite checks are not the
all-field operator-norm proof; the walk argument supplies that proof.
The algebraic border fixtures are not evaluations of the full physical
gauge integral or numerical Ward readings.

The threshold projection may jump in rank. The final text correctly
limits the source identity to a pointwise, basis-independent identity
for original fixed-module coefficients. A new integrated iteration
would require compatible measurable sectors and regularity control;
none is claimed. In particular this packet establishes no bound for
the original low Schur inverse or signed partition, no tuned mass
trajectory and no all-depth supplier closure.

The canonical score remains `1012/25=40.48`. None of B08, C14, C17 or
the signed-normalization gates is closed by this deterministic result.
