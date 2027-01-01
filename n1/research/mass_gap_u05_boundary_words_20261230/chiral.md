# A chiral one-site test for the massless normalization

This page uses the original gauge density $g_\beta$ on even
SU(2) boxes and antiperiodic fermions in all four directions.
Write $s=12n^4$, $p=s/2$, $a$ for the spacing and $L=an$.
Use $Z_m=\int g_\beta|v_m|$ with $v_m=\operatorname{Pf}(C D_m)$
and $D_m=D+m(1-D)$, $0\le m\le1$. The even-box orientation
identifies this integral with the physical vacuum. In this
section $Z_m$ always denotes the sharp partition function.

## The finite spectral identities

Let $\lambda_j$ be the eigenvalues of $D^*D$ on a configuration
of nonzero gauge weight. They lie in $[0,1]$. By the
[oriented square](OrientedSquare.lean) and the
[mass identity](Fourth.lean),

$$
 v_m^2=\det D_m,\qquad
 |v_m|^4=\prod_{j=1}^s\big(\lambda_j+m^2(1-\lambda_j)\big).
$$

Continuity gives the orientation identity at zero, including
configurations with $v_0=0$. For $m>0$ set

$$
 J_m=m\operatorname{Re}\operatorname{Tr}((1-D)D_m^{-1})
 =\sum_j\frac{m^2(1-\lambda_j)}{\lambda_j+m^2(1-\lambda_j)} .
$$

[The trace](MassTrace.lean) counts each exact zero with weight
one. The product of the complementary fractions is
$|v_0/v_m|^4$. Put $q=|v_0/v_m|$. A [finite product estimate](TraceCost.lean)
gives $1-q\le J_m\le4s(1-q)$. Define
$S_m=\int g_\beta |v_m|J_m/Z_m$, called [`softCount`](Pressure.lean).
Integration bounds $S_m$ between $1-Z_0/Z_m$ and $4s(1-Z_0/Z_m)$.

A separate [product inequality](ProductChord.lean) and
[its integral](PartitionChord.lean) imply, for $0<r\le1$,

$$
 0\le Z_{r^2 m}-Z_0\le r(Z_m-Z_0),\qquad
 2Z_m\le Z_0+Z_{4m}\quad(4m\le1).
$$

In particular $Z_{4m}\le3Z_m/2$ implies $Z_m\le2Z_0$ using
**only two positive masses in the test**. Conversely a polynomial
bound on $Z_M/Z_0$ and $1/M$ lets one choose a sufficiently high
power $a^k$ below $M$. For every fixed $\ell$, for all sufficiently
large fixed $k$ and then sufficiently fine cutoffs,
[the excess](Excess.lean) $Z_{4a^k}/Z_0-1$ and
[the count](CountDecay.lean) $S_{a^k}$ are at most $a^\ell$.

## Contact and chirality

For slot $i$ take $Q_i=\psi_i\sum_j C_{ij}\psi_j$. Then
[the ordered contraction](OrderedPair.lean) is exactly

$$
 \operatorname{order}Q_i=Q_i-1,\qquad
 {\rm Ber}_{C D_m}(\operatorname{order}Q_i)
 =\left((D_m^{-1})_{ii}-1\right)v_m .
$$

The subtraction produces the $1-D$ in the trace.
The [sum of the two chiralities](PairScaleSite.lean) is
one half of the site sum of $Q_i$ after multiplying the
physical field by $a^3$. Site independence and reflection
identify their real ordered means. Let $P_m$ be
[`barePlus`](OneSite.lean), the real expectation of the
ordered `plusRaw` field at site zero at this same bare mass.
[Summing over sites](Condensate.lean) proves

$$
 a(1-m)S_m=4 L^4 m P_m,\qquad 0<m\le1 .
$$

Thus $P_m\ge0$ for $m>0$. This is an unrenormalized one-site
quantity with the ordinary antiperiodic sea. It is distinct from
a separated renormalized condensate or a magnetic sector test.

## Equivalent conditions at a fixed period

In each row, the cutoff statement holds eventually.
[`VacuumTests`](LocalTests.lean) proves the equivalences.

| Condition | Required bound |
|---|---|
| [`Reference`](ReferenceScale.lean) | Some $M_N\in(0,1]$ has $1/M_N$ and $Z_{M_N}/Z_0$ bounded by powers of $1/a$ |
| [`Stable`](PositiveRatio.lean) | Some integer $k>0$ gives $Z_{4a^k}\le(3/2)Z_{a^k}$ |
| [`SoftTest`](SoftCriterion.lean) | Some integer $k>0$ gives $S_{a^k}\le1/2$ |
| [`BareTest`](OneSite.lean) | Some integer $b\ge0$ gives $P_{a^{b+2}}\le a^{-b}$ |
| [`UniformPlus`](UniformLocal.lean) | Some $b$ bounds the absolute value of $P_m$ by $a^{-b}$ throughout $[0,a^b]$ |
| [`AllLocal`](UniformLocal.lean) | For each fixed raw field in the dimension filtration, some $b$ bounds the value and mass Lipschitz constant of its ordered mean by $a^{-b}$ on $[0,a^b]$, at all sites |

For example, the one-site condition gives
$S_m\le 4 L^4 a/(1-m)$ at $m=a^{b+2}$. The reverse implication
uses the count decay with a sufficiently high power, absorbing
the fixed side in the choice of cutoff.

The interval statement includes **zero**. In the
[frame at $M$](MassSegment.lean) the whole interval $[0,M]$
is a segment between contractions. If $W_M(A)\le B$ uniformly
and $R=Z_M/Z_0$, the [expectation](SegmentExpectation.lean)
is bounded by $RB$. Its [mass variation](SegmentLipschitz.lean)
between $t$ and $t'$ is at most
$RB(1+R)p\,|t-t'|/M$. These estimates preserve the original
normalization throughout and yield [a uniform interval](Interval.lean)
for polynomially bounded costs.

Each row controls the same missing vacuum input. Positivity of
a partition function on every finite lattice alone gives no
bound of the required strength on its ratio.
