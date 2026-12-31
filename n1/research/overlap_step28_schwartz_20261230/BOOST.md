# Why the invariant subspace consists of scalars

Let $K$ be the joint fixed subspace of translations. The conclusion of
[Wedge.scalars](ChargeLimit/VacuumScalars.lean) is pointwise invariance
under the entire Poincaré action. The hypotheses are
[SectorBase](ChargeLimit/Signs.lean) and the article's spectrum condition
for its field multiplet. This allows arbitrary multiplicity of the
translation-invariant vectors. A vector of $K$ need not lie in the domain
of any field. The theorem makes no assumption on the proposed continued
functions, spin derivatives, vacuum compressions or ergodicity.

The result removes a hypothesis from both the [scalar](LAWS.md) and
[operator](ChargeLimit/Resolution.lean) decompositions. It does not give a
bound on the compressed words. Below, rapidity has the sign dictated by
the hat map in `Paper.Target`.

## A distribution for every invariant bra

Use the [Hilbert-valued joint kernel](ChargeLimit/WordDistribution.lean)
of the word applied to the distinguished vacuum. Separate continuity
in the Hilbert norm follows by moving adjoints through the fixed prefix.
For $x\in K$ take the inner product with $x$ in the first slot. At each
nonempty prefix, for a test supported outside the allowed suffix cone,
first take the bra in the common domain. The formal adjoint and spectral
annihilation prove zero there. For the **integrated test** this gives a
Hilbert vector orthogonal to a dense domain. This proves zero for $x$.
At the empty prefix total momentum is zero by translation invariance.
[VectorSpectrum](ChargeLimit/VectorSpectrum.lean) proves the joint
multiplier assertion, using all cuts. Product tests suffice by density.

Write $H_x(l,z)$ for the resulting [tube amplitude](ChargeLimit/VectorTube.lean)
of the label list $l$. For each fixed tube point $z$ and list $l$ it has
a representative $V(l,z)$ with $H_x(l,z)=\langle x,V(l,z)\rangle$.
It is holomorphic in $z$. Its boundary on product tests is the original
smeared matrix element.

## Rapidity and the two quarter turns

Let $S(t)=\operatorname{diag}(e^{t/2},e^{-t/2})$ and $U(t)$ its
unitary. The complexified boost $B(s)$ fixes 0 and 1 and acts on
coordinates 2 and 3 by

$$
\begin{pmatrix}\cosh s&-\sinh s\\-\sinh s&\cosh s\end{pmatrix}.
$$

[Rapidity](ChargeLimit/Rapidity.lean) checks the real matrix using
the Pauli identities. The transformation on labels $D(s)$ is the
[tensor product](ChargeLimit/BoostTuples.lean) of the actual
[one-letter matrices](ChargeLimit/BoostLabels.lean). At
$q=i\pi/2$ and $-q$ each row has a single entry of modulus one.
Both permutations are the same involution $R$ interchanging indices
2 and 3 in each strength, with the spinor index unchanged.

For real $t$, whenever both arguments are in the tube,

$$
 H_{U(-t)x}(l,z)=\sum_m D(t)_{lm}H_x(m,B(t)z).
$$

[BoostAmplitudes](ChargeLimit/BoostAmplitudes.lean) derives this on
smeared words, passes to full Schwartz tests by continuity, and uses
the phase characterization on the joint cone. The inverse boost occurs
on spacetime tests and the forward boost on frequency tests. This uses
[volume preservation and symmetry](ChargeLimit/BoostVolume.lean) for
the Euclidean pairing and [cone preservation](ChargeLimit/BoostCone.lean).

For $a>0$ use the entire matrix elements of

$$
 \gamma(u)=\int_{\mathbb R}\overline{\exp(-(t-au)^2)}\,U(-t/a)x\,dt.
$$

[BoostSmoothing](ChargeLimit/BoostSmoothing.lean) proves
$\gamma(u+r)=U(-r)\gamma(u)$ for real $r$. The conjugate compensates
for the first slot of the inner product. Local domination follows from
$|\exp(-(t-au)^2)|\le \exp(|au|^2-t^2/2)$. The norm of $\gamma$ is
[bounded on horizontal strips](ChargeLimit/BoostApproximation.lean).
Set $F_l(u,z)=H_{\gamma(u)}(l,z)$. The identity theorem along a
rapidity segment in the tube gives
[turn_value](ChargeLimit/RapidContinuation.lean)

$$
 F_l(u,z)=d_{\pm,l}\,F_{Rl}(u\mp q,B(\pm q)z),\qquad |d_{\pm,l}|=1.
$$

## The real boundary and constancy

For $i<j$ write $\Delta y=y_i-y_j$. In the positive region require
$|\Delta y_3|<\Delta y_2$ for every pair. For the negative region
replace the right side by $-\Delta y_2$. The two regions are open and
all pairs are spacelike. On the path of imaginary rapidity
$\pm i\theta$, $0\le\theta\le\pi/2$, starting from
$z=\operatorname{shifted}(\epsilon,y)$ in the matching region, the
negative imaginary time difference equals

$$
 \sin\theta\,(\pm\Delta y_2)+\cos\theta\,\epsilon(j-i).
$$

For $\epsilon>0$ it strictly exceeds the spatial imaginary length
$\sin\theta\,|\Delta y_3|$. At the endpoint the strict inequality
holds also for $\epsilon=0$. [BoostPath](ChargeLimit/BoostPath.lean)
therefore supplies the path and a continuous representative at
each real configuration in the region.

Take [independent positive normalized bumps](ChargeLimit/JostWindows.lean)
at the points. At fixed radii use the distributional boundary theorem.
Then shrink the radii. On sufficiently small supports the endpoint
expression is close to its central value, uniformly for sufficiently
small positive heights, by continuity at the central point.
[probe_limit](ChargeLimit/JostLimit.lean) passes this estimate to the
boundary using mass and absolute mass one. In particular, no pointwise
boundary value of an arbitrary distribution is presumed.

Reversing the [pairwise spacelike words](ChargeLimit/JostLocality.lean)
costs a sign. Write $y^r,l^r$ for reversal. Since $R$ is an involution,
[edge_swap](ChargeLimit/JostEdge.lean) gives in the positive region

$$
 |F_l(u-q,B(q)y)|=|F_{l^r}(u+q,B(-q)y^r)|.
$$

Reflecting coordinates 2 and 3 takes $y$ into the negative region and
interchanges the two geometric quarter turns. The new equality has the
**same** two configurations with $q$ replaced by $-q$ only in the
rapidity arguments of $F$. Combining them proves a period $4q$ for
$|F_l(u,B(q)y)|$. This modulus is bounded on a whole period strip by
the vector estimate and Cauchy–Schwarz. Thus the entire function of
$u$ is constant by [Liouville's theorem](ChargeLimit/JostPeriod.lean).

For ordered Euclidean points, multiply the last spatial coordinate
(coordinate 2 in zero-based notation) by a complex scalar. The real
segment from 0 to 1 lies in the tube. For small purely imaginary
scalars the points are quarter turns of positive-region configurations.
[WedgeUniqueness](ChargeLimit/WedgeUniqueness.lean) continues equality
along this line, then uses [throughTube_eq](ChargeLimit/TubeRecover.lean)
to reach every tube point. Boundary limits on all product tests and
cyclicity now give $\gamma(u)=\gamma(0)$. For $a\to\infty$ along the
specified sequence, $\gamma(0)\to\sqrt\pi\,x$ strongly. The shift law
proves [boost invariance](ChargeLimit/BoostRigidity.lean) of $x$.

Finally $K$ is stable under spin. Conjugating the upper unit shear by
positive diagonal spins makes the shear tend to the identity. Both
$x$ and its shear transform are fixed by these diagonal spins. Strong
continuity forces equality, and the [elementary generators](ChargeLimit/ShearDescent.lean)
give the whole group. Applying the argument to the scalar GNS realization
yields [SpectralMoments.shear](ChargeLimit/VacuumScalars.lean).
