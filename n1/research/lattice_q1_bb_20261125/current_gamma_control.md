# An independent supercurrent calibration for the collision calculation

The current must be normalized independently of the local product whose
quantum variation is being tested. This note gives a finite-box spin
projector and a separated-current benchmark. It does not determine the
Wilson current counterterm or the collision coefficient.

## Exact current gamma trace

Use the on-site current (5) of the [Wilson Ward packet](../stage30_20261124/wilson/ward/current_and_ward.md).
In four Euclidean dimensions, write F_can=F_clover/g in lattice units
and define Gamma(F_can)=(1/4) sum_(rho,sigma) [gamma_rho,gamma_sigma]
F_can,rho,sigma. Suppress color sums but contract the same two adjoint
indices. Then

    S_mu^B = Gamma(F_can) gamma_mu lambda,
    T_mu^(+) = sum_nu F_can,mu,nu gamma_nu lambda,
    sum_mu gamma_mu S_mu^B = 0,
    sum_mu gamma_mu T_mu^(+) = 2 Gamma(F_can) lambda.

The first equality of gamma traces is exact configuration by
configuration, not just a tree identity, for this site-local S.
For each bivector blade gamma_j gamma_k, conjugation by gamma_j or
gamma_k reverses its sign and conjugation by each other gamma
preserves it. The second trace follows by antisymmetry of the
curvature. The gamma contraction does not normalize the divergence
of S, and the exact four-dimensional null of S is not an absent
quantum superconformal anomaly.

## A nonexceptional off-shell projector

For the ordered amputated rows of [arXiv:2610.14242v1, Table 1](https://arxiv.org/html/2610.14242v1),
take the dimensionless gluon momentum q=(pi/2,0,0,0) with polarization
nu=3 and remove the common external phase and color delta. The
clover linear response is F_can,13=i sin(q_1), so use the sine
rather than q_1 in the local curvature rows at this finite spacing.
The same holds for the improved F13, since the complementary
momenta vanish. The linear operation

    P(M) = (1/4) tr(i gamma_1 gamma_3 sum_mu gamma_mu M_mu)

gives P(S)=0 and P(T)=2 for the Table 1 tensor signs, because
sin(q_1)=1. Do not infer the sign of a conversion of T from this
check alone. Local current normalization and the source convention
must agree before comparing signed mixing coefficients.

For a diagnostic Wilson lift of the two equation-of-motion
tensors B1 and B2 in that table, replace i slash(p) in their
amputated rows by the actual free symbol
D_W(p)=W(p)+m+i sum_h gamma_h sin(p_h), with W=sum_h(1-cos p_h).
Thus the projected rows are

    P(B1) = -(1/2) sin(p_1),  P(B2) = sin(p_1).

The scalar W+m drops out. In particular the original
p=(pi/2,0,0,pi/2) does not isolate the T row: both EOM
projections are present. For the independent current test choose
p=(0,0,0,pi/2), an allowed antiperiodic mode on 4 x 4 x 4 x 6.
Both EOM projections now vanish individually, without setting
the full rows to zero or using an on-shell massless spinor.
The gauge momentum, spinor momentum, and total insertion
momentum are all nonzero. This is a statement about these
specific tree tensors, not all possible off-shell artifacts.
The BRST-exact A1 tree row projects to zero, as does the C5
row. C4 has the same projected kinematics as part of T;
the reported zero of its coefficient in that scheme is a
separate matching input, not a projection identity.

Run `python current_gamma_replay.py` to check S, T and the
two EOM projections in all 12 ordered polarization planes.
This off-shell test is separate from the gauge-invariant
current correlator with separated support.

## Physical checks and scope of transfer

* [ArXiv:2610.14242v1, Eqs. (34)–(37)](https://arxiv.org/html/2610.14242v1#S3.SS2)
  gives Z_ST=3 C_A g^2/(16 pi^2) at one loop in its
  lattice-to-MS-bar conventions (C_A=2 here). Match the lattice
  current, generator, field and spin normalization before using
  this number. It relates schemes and is not the value of a
  4 x 4 x 4 x 6 bare current correlator.
* In [Hieda–Kasai–Makino–Suzuki, Eq. (B1)](https://arxiv.org/pdf/1703.04802#page=20)
  the normalized physical current obeys
  gamma.S^R=-beta(g)/g^2 times the renormalized sigma.F lambda
  in their noncanonical gauge-field convention. The leading
  coefficient is +3 C_A g/(16 pi^2), with
  sigma_(mu,nu)=[gamma_mu,gamma_nu]/2. Rewriting their
  curvature as g F_can makes the leading coefficient
  +3 C_A g^2/(16 pi^2) multiplying sigma.F_can lambda, in
  their current convention. Test this with a gauge-invariant
  gluino-glue spectator whose entire support is separated from
  the current and with its ordinary tree normalization. Positive
  flow time, if used, requires a continuum limit before a
  small-flow-time extrapolation. This tests current normalization,
  not the local coefficient at the bb collision.
* [Suzuki, §§4–5](https://arxiv.org/pdf/1202.2598#page=19)
  gives an action-level algebraic-renormalization framework
  for Wilson pure N=1: mass spurions, generalized BRS, and a
  quadratic source for closure modulo the gluino equation.
  Its bulk continuum identities are not exact thermal
  constant-spinor identities on the finite box. Keep local
  thermal spinor sources and any seam term of the Wilson Ward
  identity. Action-level restoration does not set the
  short-distance product contact to zero or fix its finite
  normal-product conversion.
