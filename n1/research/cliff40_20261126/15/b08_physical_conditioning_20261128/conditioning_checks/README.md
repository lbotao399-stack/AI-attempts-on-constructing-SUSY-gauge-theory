# Exact checks of the constructive conditioning engine

28 November 2026 UTC. Human operator: Li Botao. Implementation and
certificate: ChatGPT, GPT-6 Astra Pro, `/root/normalization`.
Analytic conditioning theorem: separately authored by `/root` in
`../conditioning/constructive_complete_physical_conditioning.md`.
Input: `f368a97fba6afa57ba472e898fe71144a4a1aa5d`, original
Wilson–Majorana B08, Issue 149, PR 166.

The verifier passes **21 primary grouped exact checks**. Its complete
source coverage is 8,192 source subsets across two twelve-coordinate
Majorana fixtures. Subset counts, grid centers, derivative orders and
rational parameter cases are coverage within those groups, not additional
primary checks.

This checks the specified certificate operations. It does **not** evaluate
the original N=36 Wilson integral or produce a numerical lower margin for
that lattice. The actual-model strictness theorem and the separate
conditioning proof establish the analytic termination claim.

## Replay

```sh
python3 -I -B continuation40p40/conditioning_checks/verify_exact_conditioning_engine.py --check
```

For a distinct replay receipt, append `--output` and the desired separate
JSON path. The only nonstandard dependency is SymPy; the certificate
records version 1.14.0. All arithmetic used for the checks is rational or
exact symbolic arithmetic. No floating tolerance is used.

## Checked operations

The exact normalized SU(2) Haar formula is tested on all four quaternion
coordinates, odd moments, mixed moments and the complete sphere relation
through degree twelve. Separate gauge histories are retained in products.
A sign-sensitive negative control gives

\[
\left(\int q_0^2\,dU\right)
\left(\int(q_1^2-1/5)\,dV\right)=\frac1{80},
\]

whereas incorrectly sharing the history gives

\[
\int q_0^2(q_1^2-1/5)\,dU=-\frac1{120}.
\]

The direct exterior-algebra exponential and source multiplication are
compared with independently recursive complementary Pfaffians for every
one of the 4,096 source subsets in each twelve-coordinate fixture. All
four original spinor positions and all three colors are retained. One
fixture has noncommuting adjoint shifts in the original Clifford frame;
the other is a singular complete congruence with zero vacuum Pfaffian and
nonzero source coefficients. No many-time matrix inverse is used. These
are finite algebra fixtures, not substituted physical lattices.

The fixture convention is the original negative quadratic action
\(\exp[-\psi^T(CD)\psi/2+\eta^T\psi]\), with the canonical
oriented-measure divisor Pf(C) retained. Both the complementary
half-degree sign and the source-ordering sign are included explicitly.
The disclosed pre-freeze review by `/root/physical_current` identified
that the initial generic fixture had instead used the positive quadratic
exponential. The final checker uses the original negative action and
records its orientation in the certificate.

Taylor enclosures use the global Lagrange remainder for exp(-x), x>=0;
they are checked against independent reciprocal bounds from the positive
series for exp(x). The four half-products in the raw Wronskian have the
exact uniform error bound \(6M^2T\) when \(T\le1\). The mesh uses
the theorem's safe |m|<=1 derivative majorant, the beta-power weights, and
the least common number of subdivisions of both axes. A zero-Wronskian
control is never accepted merely because its partition is positive.

Further exact checks cover Laurent beta coefficients with their complex
rational parts, complete explicit contact derivatives, the zero-free
complex partition disks, mixed normalized inverse derivatives, the
raw-to-normalized evaluation error with signed sources, the complete
original residual graph identities, exhaustive finite coordinate boxes,
the physical mass error budget, quotient neighborhoods and the rational
enclosure of the unchanged running coupling.

## Fully executed generic positive fixture

The fixture is one complete normalized SU(2) Haar link, with mass in
[-1/8,1/8], beta in [1,2] and exact weight
\(\exp[-\beta(1-q_0)/8]\). The seven unweighted integrands, in order
partition, c_1(t), c_1(t+1), c_1(t-1), c_2(t), c_2(t+1), c_2(t-1), are

\[
1+m^2+q_1^2,\quad m,\quad m/2,\quad -m/2,
\quad1+mq_0,\quad1/2,\quad3/2.
\]

Their common coefficient-sum majorant is 3. The exponential argument is
between zero and one half on this rectangle. The engine rejects stages
one through three and accepts stage four. Its exact certificate is:

| Quantity | Exact value |
|---|---:|
| Taylor polynomial degree | 4 |
| Taylor remainder bound | 1/3840 |
| Grid | 9 by 9 |
| Number of exact cell centers | 81 |
| Uniform polynomial variation bound | 203003/3538944 |
| Partition approximation error | 1/1280 |
| Raw Wronskian approximation error | 9/640 |
| Certified partition lower bound | 1/16 |
| Certified normalized Wronskian lower bound | 1/144 |

The certificate JSON contains every stage, exact center minima, derivative
majorants, source coverage and all error data. These fixture bounds are
not assigned to the original Wilson model. The original-model algorithm
has the full original link and source count, and the actual-model proof
is required for its claimed termination.

## Authorship and review boundary

The proof author supplied the conditioning algorithm and its constants;
this file and code implement independent exact checks. The strict
physical Wronskian proof was authored by the same agent as this verifier,
so this verifier does not provide independent mathematical acceptance of
that strictness theorem. `/root` separately reviewed that theorem.
Distinct review of this engine is recorded separately and must not be
confused with its author's replay. No score is assigned by this file or
certificate.
