# The four-dimensional N=1 SU(2) continuum problem

Research against main revision 28125645cc2bddb0dd1553714eef54a1ef6475e2.
All constructions here retain the target gauge group and one adjoint
Majorana gluino. The four-dimensional quantum existence theorem remains
unproved. None of the conclusions below uses the separate compact-link
differential-form Hamiltonian or substitutes the constant-mode integral.

## Exact results

| Result | Scope and proof |
|---|---|
| A joint gauge–Majorana regulator has positive normalization and link-reflection positivity | With Wilson Majorana hopping on an even open time slab and $0\le\kappa\le1/8$, the exact crossing factorization and open-chain spectrum give a strictly positive partition-function bound. Both the smooth admissible gauge weight and ordinary Wilson gauge weight qualify. [Full finite-volume proof](wilson_majorana_reflection.md). Its interacting critical mass and continuum limit are unproved. |
| The native reconstructed adjoint bundle lifts to SU(2), and separated gluino correlators obey the exact ordinary chiral order-four symmetry | With fundamental plaquette norm at most $1/200000$ and the existing locality thresholds, the explicit intertwiner has $\lVert M_i-1\rVert\le11979/25000<1/2$. The index is divisible by four. Berezin integration by parts proves the separated-site selection rule, including zero-vacuum-weight sectors. [Geometric and quantum proofs](separated_chirality.md). |
| No choice of the native gauge stabilizer coefficient satisfies the positive-transfer spectral moment signs | The temporal transverse link covariance has $c_2-2(m_2+1/6)c_1\le-394853/8257536$. [Complete reconstruction and proof](native_transfer.md), [independent derivation](native_free_covariance_audit.md). This is a free covariance criterion, not an interacting gauge-invariant positivity no-go. |
| A smooth admissible pure-gauge weight has nonnegative transfer coefficients and no admissibility boundary flux | Autocorrelate a nonnegative smooth class function supported in a sufficiently small SU(2) ball. Couple the same Majorana operator on the smaller admissible support. Its finite normalization remains positive. [Construction and exact character calculations](reflection_positivity_audit.md). Positivity of the coupled gauge–Majorana functional remains a separate question. |
| Global reweighting from Wilson measure fails under an explicit logarithmic-coupling condition | The hard-admissible event has probability at most $\exp[-n^4e^{-\beta\Delta}/14]$, with $\Delta=12\varepsilon^2(1-\varepsilon^2/8)^2(1-\varepsilon^2/16)$. Every normalized density supported there has divergent global $L^p$ norms in the stated regime. [All-size proof](admissibility_support.md). |
| Vacuum Pfaffian bounds do not control gluino insertions | Exact zero-mode examples and the support-corrected partition-function variance identity identify distinct estimates for Pfaffian-minor measures. [Proofs](transfer_bounds.md). |
| Local physical supersymmetry breaking has no independent dimension-9/2 SU(2) remainder after current and equation insertions | The exact tensor and Grassmann calculation is in [conditional_restoration.md](conditional_restoration.md). A chirally covariant composite prescription and uniform cutoff estimates are hypotheses, not established conclusions. |

The new pure-gauge weight is a proposed regulator change. It does not
inherit the finite-spacing Ward calculations of the old gauge action.
Its smooth support also does not make its action analytic near the identity.

There are two distinct fermion routes here. The native cell-blocked
Majorana operator has the proved separated chiral symmetry, while its
coupled reflection positivity remains unresolved. The Wilson Majorana
route has the proved finite-slab link-reflection inequality, while its
mass must be tuned. The virtues of these two different operators cannot
be combined into a claim about a single regulator.

## What a continuum existence proof still needs

The required result is a nontrivial four-dimensional limit of the joint
gauge and gluino correlation functions, with positivity, locality, the
supersymmetry Ward identities including contact terms, and the physical
supercharge algebra. Finite-dimensional normalization, perturbative
renormalizability, and local operator classification establish none of
those limits by themselves.

The local classification reduces the possible renormalized Ward insertions.
It does not bound their expectation values uniformly in the cutoff.
The precise conditional statement is given in
[conditional_restoration.md](conditional_restoration.md). A positive
vacuum Pfaffian is insufficient because gluino insertions give other
Pfaffian minors, including contributions on sectors of zero vacuum weight.

The subsequently released pure Yang–Mills theorem is real mathematical
input, but its stated measure has neither the adjoint Majorana Pfaffian nor
the hard admissibility restriction. Its use here requires an additional
matter construction; the global density route examined here fails.
[Pinned public-source audit](public_theorem_audit.md).

## Reproduction

Run the local verification entry point with the repository's Python and
SymPy requirements:

    python3 -I -B n1/research/continuum_20261123/verify.py

The checks use exact rational, algebraic, and symbolic calculations.
Finite computations certify the displayed algebra; the analytic
all-lattice-size statements are proved in the accompanying notes.
[Independent reviews](independent_review.md) keep the derivations and
their reviews separately attributed.
