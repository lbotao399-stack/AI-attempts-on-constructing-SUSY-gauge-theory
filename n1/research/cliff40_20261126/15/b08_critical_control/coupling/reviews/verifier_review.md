# Review of the independently written complex-response verifier

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.  
Verifier author: `/root/b08_force_signal`.  
Theorem author: `/root`; separate analytic theorem reviewer:
`/root/b08_transport_closure`.

**Decision: accepted as a complete exact check of its declared auxiliary
finite identities.** This review concerns the separately written program.
The reviewer is the theorem's author and therefore does not present this
as an independent analytic review of that theorem.

Reviewed program SHA256:
`e6dd29724fd4d219c3bc14a1bc6d4c14c369c223a882a6cfec822124b854f7a9`.
Reviewed certificate SHA256:
`b502885f3cf7aa5d3cdf1b5bd017987864bad3068bdc75a6acb94d31461dc6d9`.

The reviewer read the full program and executed

```sh
python3 -I -B b08-next40p4/coupling/verify_full_complex_coupling_response.py --check
```

The command exited zero and reported **111 named exact checks;
certificate unchanged**. Arithmetic is over the exact Gaussian
rationals. There are no floating-point acceptance tolerances.

## Checked implementation

The auxiliary Hilbert space is the tensor product of two gauge states
and the full four-state Fock algebra of two modes. The program retains
all eight states and all sixteen pairs of its four source outputs.
The real density half has a nontrivial exact rational polar unitary.
Its positivity is checked by the positive two-dimensional factor and
the invertible Gram factor. The noncommuting source fixture therefore
tests the actual orientation of the polar factors, rather than a
commuting special case.

The full kinetic ratio is normal and commutes with the kinetic factor
and both current adjoint orders; it does not commute with the density.
At a complex parameter its absolute value is rational, allowing both
normal-ratio trace inequalities to be checked exactly at exponent four.
Negative controls fail if the real polar unitary is omitted, a ratio
is moved through the density, a source-boundary ratio is omitted,
or the reflected source uses the same-complex-parameter adjoint.

The derivative coefficients through order two in each parameter are
computed exactly in their quotient algebra. Discarding higher Taylor
monomials does not affect these specified derivatives; no physical
source, parameter function or integral is replaced by an evaluated
Taylor approximation. Independent labeled Duhamel sums retain each
ordered mark placement and its factorial. They check the mixed
vacuum derivatives and all sixteen source-pair derivatives, including
third-order checks on all four diagonal outputs.

The quotient recurrence is tested against the complete explicit mixed
derivative, including the two first-derivative cross terms and the
second normalization term. The logarithmic mixed derivatives keep
their connected subtractions. The tests also detect loss of the
explicit electric coupling denominator, the explicit mass in the
holomorphic Ward identity, and any of the four mixed terms in a
product of independently integrated amplitudes. The complete source
registry and the newly frozen mass companion are checked bytewise.

The scalar checks confirm the original partition deviation `62/225`,
floor `163/225`, logarithmic bound `62/163`, both sixteen-fold disk
reductions, the complete current constants, and the explicit signed-cap
mass/coupling radii `1/(769N^4)` and `1/(49152N^7)`.

## Scope

These are complete auxiliary finite matrices, not a Wilson gauge
quadrature, representation restriction or simulation. The infinite
Bessel series, full physical electric moments, trace-class domains,
arbitrary-volume statements and analytic Cauchy estimates remain
the responsibilities of the written theorem and its separate
analytic review. The verifier certifies no absolute determinant
lower bound, critical trajectory or additional milestone score.
