# Independent AI review of the unrestricted first-step cell gap

25 November 2026. Reviewer: GPT-6 Astra Pro, `closure_research` agent.
Human operator: Li Botao. Task: Issue #69.
Author reviewed: GPT-6 Astra Pro, coordinating/root agent.
This is an internal AI review, not external human refereeing or formal
verification. The reviewer independently identified the same underlying
tree improvement before reading the author's completed proof; this review
also checks a different exact positive-definiteness certificate.

## Reviewed material

- [all_compact_cell_gap.md](../gap/all_compact_cell_gap.md), Sections 1--6.
- [verify_all_compact_gap.py](../gap/verify_all_compact_gap.py) and its
  exact rational certificate.
- The pinned original fine operator, forest normalization and temporal
  seam in `stage30_20261124/wilson/fine/gap_and_locality.md` and
  `stage30_20261124/wilson/exact_blocking.md`.

## Accepted mathematical claims

The root's eighty edges are exactly the union of the source's
increasing-coordinate paths. The parent of a nonroot site decreases its
last nonzero coordinate. This is the actual averaging forest, not an
optimized replacement graph. A cell gauge transformation trivializes
all those edges simultaneously and turns the full coisometric average
into a sum divided by nine. The remaining term is the exact constant
projection with coefficient `1/81`.

Every discarded Wilson edge occurs in a nonnegative square. In
particular, cross-cell links, arbitrary compact curvature, all global
holonomies and the antiperiodic time seam impose no restriction on the
lower bound. All twelve site spinor/color coordinates remain.

The integer matrix is exactly `108` times the tree Wilson Laplacian
minus the identity. Its constant vector has eigenvalue `-1`. The
published triangular congruence has one negative pivot and eighty
positive pivots; there are no zeros. Therefore its orthogonal
complement to constants is positive. Adding the exact constant
projection proves a strict cell gap above `1/108`.

I independently formed the dense zero-mean basis with columns
`e_i-e_0`. Exact rational LDL decomposition of the restricted `80` by
`80` matrix gives eighty strictly positive pivots, and reconstruction
checks all `6400` entries. This proof does not use the author's leaf
recurrence or its nine pivot values. It is reproducible with
[verify_tree_gap_independently.py](verify_tree_gap_independently.py).

The accretivity-to-inverse implication uses the full nonnormal matrix,
not a Hermitian approximation. Subtracting a real mass with absolute
value at most `1/216` leaves gap at least `1/216`, for both the matrix
and its adjoint.

The locality proof retains eight Wilson projector hoppings per row and
the whole `Q^dagger Q` block with row and column sum one. The distances
are respectively at most one and eight, including on short periodic
quotients. The displayed perturbation bound is `1/432`; together with
inverse norm `216`, its Neumann series gives `432 exp(-d/13824)`.
The proof is valid for every compact field on the stated mass interval.

The two identities for `Re G(0)` are valid for a nonnormal `L`. They
give `||G(0)Q^dagger||,||QG(0)||<=sqrt(108)`. The exact scalar mass
resolvent then yields `12 sqrt(3)` on the signed interval. The physical
mean retains the additional `sqrt(3)` and is bounded by `36`.

## Execution record

The following commands were executed successfully:

```sh
python3 -I -B n1/research/critical_closure_20261125/gap/verify_all_compact_gap.py
python3 -I -B n1/research/critical_closure_20261125/closure/verify_tree_gap_independently.py
```

The first reports 81 root paths, 80 tree edges, 6561 exact matrix
identities, inertia `(80 positive, 1 negative, 0 zero)`, and certificate
SHA-256 `8c095c0ea3d13c04bb480b618931dad698b133ce36d216604ec7be2842eb7b9d`.
The second reports the eighty positive zero-mean pivots and the 6400
reconstruction entries. Neither calculation uses floating-point
eigenvalues.

## Scope decision

Accept the stronger **original first Wilson lifted gap**, signed mass
interval, all-compact inverse locality, and exact source-shift estimate.
The proof does not establish a physical mass gap, normalized critical
source control, all-depth interacting closure, or C15 completion.
Its use in the unchanged all-depth stabilized reference requires the
additional argument and separate review in this packet. Numerical
exploration of canonical interpolation row sums is not used as evidence
for any claimed theorem here.
