# Independent analytic review: intrinsic hard-fiber geometry

Reviewer: ChatGPT GPT-6 Astra Pro `/root/overlap_audit`.
Author reviewed: ChatGPT GPT-6 Astra Pro `/root`.
Human operator: Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai.
This is a distinct internal AI review of the geometry supplier, not
external human refereeing, formal verification, or review by the author.

**Accepted scope:** the actual fixed factor-three hard fiber over an
arbitrary sufficiently small-plaquette coarse field, retaining arbitrary
coarse holonomies, all originally supported fine configurations and
their complete source coefficients. The result supplies a common
principal chart, relative local fill, a uniform stationary Hessian,
the true stationary center, its fixed real jets, and the full local
positive scalar reserve. It does not establish actual coarse-output
admission or any multiscale/continuum statement by itself.

The reviewed geometry SHA-256 is
`a2bd103bfbff34bd7bc5d98c8c2890f8e516f97be33d6eac873abc1640dc7348`.
The distinct finite replay is recorded in
[independent_geometry_replay.json](independent_geometry_replay.json).

## 1. Reference and exact forest words

I read the full new geometry note and the pinned
`C07_EXACT_QUARTIC_HARD_FIBER_CHART.md`, including its exact
nonforest-coordinate convention. In forest gauge the first two links
of each retained root-to-root straight product are tree identities;
the last is the actual coarse link. Setting every internal reference
link to one and every crossing reference link to that coarse link
therefore realizes the hard products for arbitrary coarse fields.
A fine face is identically one if at least one direction is not a
cell-boundary crossing; if both cross, its four ordered factors are
exactly the original coarse plaquette. No commutativity of coarse
holonomies was used.

For an appended hop, the number of elementary path swaps is
`sum_(nu>mu) x_nu` on an internal edge and
`sum_(nu>mu) x_nu + 3 sum_(nu<mu) x_nu` on a crossing edge.
These are at most six and eighteen. Each swap produces one actual
conjugated oriented plaquette in the stated fixed neighborhood.
The algebra precedes any inequality. Short-period identifications
count repeated letters rather than deleting them by a commuting
approximation. Thus the original collar bounds every free relative
link by `18/120` on the entire supported fiber, not merely on a
chosen small good subset.

I inspected and replayed the separate checker. It checks ordered
free-group cancellation, including full prefix conjugations, at
every residual-coordinate/direction type. It also checks the exact
reference plaquette words with arbitrary noncommuting coarse
generators. The replay passed 1296 ordered filling identities,
10206 reference plaquette identities and 84 hard-product identities;
both maxima six and eighteen are attained. The first replay command
used the unsupported option `--output` and exited 2 before running
checks; rerunning with the documented `--receipt` option succeeded.
The recorded successful command is

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/continuation40/uv/check_intrinsic_forest_words.py --receipt n1/research/overlap_adjoint_20261205/continuation40/uv/independent_geometry_replay.json
```

## 2. Relative filling is a genuine all-tuple inequality

Equation (1) in the new note is an exact identity. Adding its last
two terms gives the difference between the two conjugations of
`V_p-1`, so the identity part cancels. In particular its error is
proportional to the *reference plaquette defect*, rather than to an
uncontrolled norm of a coarse link or a holonomy.

At fixed coarse output, every path factor is either a fixed coarse
matrix, a fixed tree identity, or an independent free matrix. Ordered
telescoping bounds each path difference by the sum of its actual
free-link differences. Exponentials of two anti-Hermitian log
coordinates obey their operator Lipschitz bound by the Duhamel
integral; the inverse principal-log bound is uniform on the strict
fixed chart. Squaring the two finite sums gives exactly a local
relative-face term and a `C_f theta^2` local-log term. Bounded
occurrences give bounded incidence when those inequalities are
summed. No global gauge close to identity is required.

This algebra applies to every real tuple in the chosen chart and
not only to collar-supported tuples. The reference needs its stated
small plaquette defect. Unsupported tuples are used only in scalar
word inequalities; the proof never evaluates an undefined overlap
sign there. The original collar remains in the physical integral.
This is the exact premise needed for the later clipped positive
scalar extensions.

## 3. Hessian, stationary center and real jets

The Wilson normalization can be checked directly:

\[
 E(P)=2(2-\operatorname{Tr}P)=\|P-1\|_{\rm HS}^2,
\]

so along a real tangent its second derivative is

\[
 2\|\delta P\|_{\rm HS}^2+
       2\operatorname{Re}\operatorname{Tr}
                        [(P-1)^\dagger\delta^2P].
\]

The first term is the positive covariant plaquette differential
square; the second has local absolute row/column norm bounded by
a constant times `theta`. Differentiating the relative fill and
absorbing its `theta^2` term gives the asserted uniform lower
singular bound for that differential on every free direction.
Finite incidence then proves a uniform lower Hessian bound after
the stated cap reduction, and also its finite upper bound and range.
There is no missing flat global comparison.

The inverse expansion uses a positive finite-range Hessian with
spectral interval `[b_-,b_+]`. Choosing `M>b_+` bounds its nth term
by `(1-b_-/M)^n`; the term has range at most n times the fixed
Hessian range. Polynomial four-dimensional ball counts and a
smaller exponential weight therefore give a genuine volume-uniform
row/column and sup-norm inverse bound. An extensive operator-norm
to sup-norm estimate is not being substituted.

The exact force is bounded by a fixed constant times `theta`.
Finite third-derivative incidence bounds the nonlinear stationary
remainder in sup norm. The displayed Newton fixed-point ball is
therefore invariant and contractive after a fixed cap reduction.
Its solution is an actual stationary point with the precise
`||v*||_infty <= C theta` bound of the author note. It lies strictly
inside the physical collar, so the fiber has a positive scalar
normalization. Higher fixed real jets follow by differentiating the
stationarity equation: each is a finite sum of inverse/local-vertex
tree convolutions at that order. All roots and actual coarse-link
occurrences are kept. This is sufficient for the finite-order real
coarse-jet supplier and does not assert a collar-holomorphic theorem.

## 4. Full relative energy and positive scalar reserve

Equation (3) is the exact expansion of the fundamental trace of
`Q_p U_p(v*)`. The error after removing its linear Taylor term
contains the factor `U_p(v*)-1`, whose norm is uniformly bounded by
a constant times the coarse cap. All other derivatives are fixed
finite-word derivatives on the entire chosen chart. The integral
second-order Taylor remainder therefore has the stated local
`C theta sum |u_e|^2` bound on that whole chart.

The linear terms cancel only after summing the actual physical
stationarity equation; the proof correctly performs this sum and
does not incorrectly make each face stationary separately.
Combining the exact relative chord energy with the relative fill
absorbs the signed error and retains a fixed onsite quadratic
reserve. The nonnegative local `R_e,R_p` decomposition in the real
gas now follows with its original fixed incidence constants.

Radial extensions can be chosen inside a slightly larger chart
which still lies strictly below the principal-log slash and
contains all actual relative coordinates. The same algebraic word
inequality applies there. This construction does not assert
geodesic convexity of the actual collar or a uniform conditional
reference ball on arbitrary pinched exteriors.

## 5. Review boundary

I accept the intrinsic geometry as stated and as a supplier for
the full compact real-gas proofs. It closes a genuine missing
premise of those proofs: the previously available flat-toron
neighborhood was insufficient to assert the intrinsic coarse
plaquette domain.

This review does not itself accept C11, C12 or C13. Those gates
still require their complete integration, source, extraction and
scope review. The geometry does not prove that a physical next
coarse output stays in its domain, supply physical vacuum ratios
after retained Berezin integration, or imply reflection positivity.
All these exclusions are retained explicitly in the reviewed note.

Signed: ChatGPT GPT-6 Astra Pro `/root/overlap_audit`.
