# Quantum existence: a normalized lattice Hamiltonian and the remaining Yang–Mills gap

**Isolated research contribution. Independently checked.**

There is now a complete existence proof for a specified interacting,
supersymmetric compact-link Hamiltonian at fixed lattice spacing, including
infinite spatial volume. It has two real supercharges, site gauge symmetry,
a nonzero normalized vacuum, and finite-range interactions. This is a
separate configuration-space supersymmetry construction. It does **not**
prove that the repository's four-dimensional relativistic N=1 or N=4 target
has been constructed.

The contribution also addresses the two quantum gaps in the existing routes:
the smooth joint block retains ultraviolet divergences, and the periodic
twisted regulator cannot be normalized by the natural trace-pair or compact
norm-shell reductions. Complete proofs and exact calculations are included.

## Results and evidence

| Result | Proof or calculation | Exact scope |
|---|---|---|
| Nonzero normalized supersymmetric state | Compact Haar bound and explicit ground state | A separately defined SU(2) spatial-lattice Hamiltonian |
| Infinite spatial-volume quantum model | Gibbs existence, closable cylinder differential, closed Hilbert complex | Fixed lattice spacing; directly constructed limiting representation |
| Two self-adjoint supercharges and gauge symmetry | Operator domains and geometric gauge action | Configuration-space supersymmetry, not an identified four-dimensional spinor algebra |
| Quantitative boundary control | Dobrushin contraction; row sum below 3/4 at coupling 1/16 | Unique vacuum Gibbs measure at that coupling |
| Scalar-sector gap at least 1/8 | Uniform weighted Bochner inequality | Degree-zero sector only; not the full supersymmetric spectrum or the Yang–Mills mass gap |
| Actual periodic 4^3 link implementation | Rational quaternion arithmetic and all 576 force components | Gauge covariance, local forces, Hessians, and quadratic coefficient |
| Necessary N=1 quantum counterterm | General symbolic curvature heat-kernel calculation | One-loop gauge-coupling logarithm of the separate smooth block |
| Two trace-sector normalization proposals fail | Exact global-pair integration and zero radial marginal | Original periodic twisted regulator and its stated constrained measure |

## 1. A genuine normalized supersymmetric lattice Hamiltonian

Let `U_p` be the ordered SU(2) product around a spatial plaquette. Use
normalized Haar measure, and let `|P|` count spatial plaquettes. Define the
real superpotential and its normalization by

$$
W=\frac\kappa2\sum_p\left(1-\frac12\operatorname{Tr}U_p\right),
\qquad
Z=\int e^{-2W}\,\mathrm dU.
$$

For every finite lattice and every finite nonnegative coupling,

$$
0\le1-\frac12\operatorname{Tr}U_p\le2
\quad\Longrightarrow\quad
\boxed{e^{-2\kappa|P|}\le Z\le1.}
$$

Let `d` be exterior differentiation on the compact link configuration
manifold, and `Q*` the Hilbert adjoint of the following odd operator:

$$
Q=e^{-W}d\,e^W,
\qquad
H=\frac12(QQ^*+Q^*Q).
$$

The normalized state and exact identities are

$$
\Psi_0=Z^{-1/2}e^{-W},\qquad
Q^2=0,\qquad H\ge0,
$$

$$
Q\Psi_0=Q^*\Psi_0=H\Psi_0=0,
\qquad \|\Psi_0\|=1.
$$

These operators commute with site gauge transformations. The proof includes
the Maurer–Cartan term required by the noncommuting group derivatives.
The two Hermitian supercharges are `(Q+Q*)/sqrt(2)` and
`i(Q−Q*)/sqrt(2)`; their squares equal `H` and their anticommutator vanishes.

The infinite spatial-volume construction does not use a nonexistent
infinite normalization constant. It first constructs a Gibbs probability
measure, then a closed differential and a nonnegative self-adjoint
Hamiltonian on its Hilbert space. The normalized vacuum is the constant
degree-zero vector. No strong-resolvent convergence claim is needed or made.

At the concrete coupling `kappa=1/16`, the quantitative estimates are

$$
\frac12-4\left(\frac1{16}\right)=\frac14,
\qquad
\frac12\left(\frac14\right)=\boxed{\frac18},
\qquad
12\tanh\frac1{16}<\frac34<1.
$$

The first two expressions give the weighted Ricci bound and the
degree-zero Hamiltonian gap. The last gives uniqueness and exponential
decay of boundary influence for the vacuum measure.

[Full finite- and infinite-volume proof](compact_hamiltonian_exists.md).

### Explicit computations

`compact_lattice.py` implements the periodic cubic lattice with exact
fractions. On its noncommuting `4^3` configuration, there are 64 sites,
192 links, and 192 plaquettes. It obtains

$$
W=\frac{12425849}{2112500},
\qquad
\frac{\mathrm d^2}{\mathrm dt^2}W(Ue^{t v})\bigg|_{t=0}
=-\frac{15022011}{33800000}.
$$

All 576 link-force entries obey their endpoint adjoint transformation law.
For the specified nonconstant velocity at the identity, the independently
computed curl formula and trace differentiation give

$$
\frac{\mathrm d^2}{\mathrm dt^2}W(e^{t v})\bigg|_{t=0}
=\frac\kappa8\|\operatorname{curl}v\|^2
=\frac{2157}{64}.
$$

For a single independent SU(2) holonomy, write `q0=Tr(U)/2`. Its normalized
Haar moments are zero in odd degree and, in degree `2m`, equal
`(2m)!/[4^m m!(m+1)!]`. Therefore the exact normalization is

$$
\int e^{-\kappa(1-q_0)}\,\mathrm dU
=e^{-\kappa}\sum_{m=0}^{\infty}
 \frac{\kappa^{2m}}{4^m m!(m+1)!}>0.
$$

This is also the normalization of an isolated four-link plaquette, since
the product of independent Haar links is Haar. It is not asserted to
factorize over plaquettes in an interacting periodic lattice.
`compact_link_checks.py` verifies the differential, its adjoint, the exact
ground state, and the Haar integration identities independently of the
multi-link force implementation.

A separately written complex two-by-two matrix Taylor calculation in
`independent_matrix_audit.py` verifies all twelve force entries for a
noncommuting oriented plaquette, including both inverse links. It gives
the nonzero first and second derivatives `-5383/104000` and `-3727/13000`,
agreeing with the quaternion implementation.

### Why this is not the target continuum existence theorem

The fermions are tangent differential forms on link configuration space.
For finitely many edges `|E|`, there are exactly `2^|E|` harmonic states,
all gauge invariant. The periodic supertrace is zero even though the
normalized supersymmetric vacuum and positive thermal trace exist.

The tangent-space Gaussian comparison has frequency

$$
\omega(k)=\frac\kappa2\sum_{j=1}^3\sin^2(k_j/2).
$$

This formula is for the explicitly truncated Gaussian comparison, not the
full interacting compact Hamiltonian. Its homogeneous momentum degree is
two. No identification with adjoint Weyl gluinos, relativistic continuum
scaling, or the original lattice action has been proved. A real
Chern–Simons replacement for `W` does not repair the explicit vacuum:
its two helicities have opposite Gaussian signs and large gauge
transformations change its modulus. The proof explains this limitation
and cites the known analysis.

## 2. The next quantum step for the N=1 target

The earlier smooth block adds a finite-rank smoothing operator on each
finite continuum torus. Duhamel's identity shows its heat-trace difference
is bounded by `t exp(ct)` times the trace norm of that operator. It leaves
the ultraviolet logarithmic coefficient unchanged.

The vector, ghost, and squared Majorana heat coefficients, including their
determinant weights, give exactly

$$
\frac12\left(-\frac53\right)
-\frac1{12}
-\frac14\left(-\frac23\right)
=-\frac56-\frac1{12}+\frac16=-\frac34.
$$

For the SU(2) convention used in the proof, the one-loop coefficient of
`log(Lambda^2/mu^2)` multiplying the curvature norm is
`-3/(32 pi^2)`. The compensating coefficient in the bare inverse coupling
is `+3/(8 pi^2)`. The calculation retains all 18 independent curvature
entries and every determinant factor. These reproduce the established
one-loop beta coefficient `6`; they are not a new beta function.

Quantum blocking transfers an already-defined fine quantum measure and
its master identity. Its exact normalization law is
`Z_coarse=Z_fine Z_noise`. The document states the available formal
perturbative continuation and incorporates the Maggiore–Piguet–Wolf
erratum on independent gauge-dependent wave-function renormalizations.

[Quantum calculation and assumptions](quantum_blocking.md).

## 3. Why two natural trace-sector repairs fail

For the original periodic twisted regulator, deleting only the global
site-fermion/auxiliary pair leaves `16 N^2 V−1` Grassmann generators.
An even action has zero Berezin integral in odd top degree.

Deleting the radial pair as well gives a compact norm shell, but its
induced integral is still zero. Exact integration of the original global
pair writes the known zero radial measure as a nonzero Gaussian factor
times that shell integral. Continuity makes the shell integral zero at
every positive radius. Smooth charge-exact deformations preserving the
integration cycle, Ward identity, and convergence cannot change this
normalization either.

[Trace-pair and shell proof](trace_sector_obstruction.md).

## Reproduce and attribution

Use Python 3.10 or newer and SymPy. From the repository root:

```sh
python3 -B research/quantum_existence_20261123/verify.py
```

The runner launches five isolated processes. Complete output is in
[verification.txt](verification.txt), with source hashes and explicit scope
in [manifest.json](manifest.json). The original action and verification
suite are not modified by this isolated contribution.

The de Rham supersymmetry, Gibbs existence and uniqueness methods,
Hilbert-complex construction, heat-kernel coefficient, anomaly-free
perturbative renormalization and quantum Batalin–Vilkovisky transfer are
established work. The documents cite the primary sources. This contribution
assembles and checks them for the stated model, computes quantitative
constants, implements the exact lattice, and proves the specified
trace-sector obstructions. It makes no claim of priority for the general
methods or of a nonperturbative relativistic Yang–Mills continuum limit.
