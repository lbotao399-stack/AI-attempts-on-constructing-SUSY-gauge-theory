# The paired evolution and the two reflection planes

## Positive evolution

[GramEvolution](GramEvolution.lean) works on finite complex matrices.
For arbitrary drift $A$ and finitely many channels $D_i$, set

$$
\mathcal L(M)=AM+MA^\dagger+\sum_iD_iMD_i^\dagger .
$$

Nonnegative time is included by replacing $A,D_i$ with $uA,\sqrt{u}D_i$.
For $t>0$ the following identity holds in the original operator order.

$$
 t^{-1}M+\mathcal L(M)+tAMA^\dagger
 =t^{-1}(I+tA)M(I+tA)^\dagger+\sum_iD_iMD_i^\dagger.
$$

The right side preserves the positive cone. Every power of this map
does too. Its exponential is the norm limit of positive sums, and
the cone is closed. The term $t^{-1}\mathrm{Id}$ in the generator
multiplies the exponential by the positive scalar $e^{1/t}$.
Remove it at each fixed $t$ and use continuity at $t=0$. This proves
$\exp(\mathcal L)(M)\ge0$ for $M\ge0$ without a bound uniform in the
diverging shift. The intermediate generator includes a correction,
which is absent from the limiting evolution.

## Mixed blocks and integration

Take any finite sample of half configurations $x$. Apply the preceding
theorem to block-diagonal matrices with blocks $A_x,D_i(x)$. Extraction
of the $xy$ block intertwines this generator with

$$
\mathcal L_{xy}(M)=A_xM+MA_y^\dagger+\sum_i D_i(x) M D_i(y)^\dagger.
$$

[Block extraction](GramEvolution.lean) proves the intertwining of the two
exponentials using the convergent power series. Individual mixed
blocks need not be positive.

Let $T_{xy}=\exp(\mathcal L_{xy})$, let $B_x,F_x$ be arbitrary matrices
and $v_x$ arbitrary complex vectors. The kernel for a whole insertion is

$$
f(x,y)=\operatorname{Re} v_x^\dagger T_{xy}\left(
 F_x\,T_{xy}(B_x B_y^\dagger)\,F_y^\dagger\right)v_y.
$$

The initial block matrix is the product of a stacked column of $B_x$
with its adjoint. Evolution, conjugation by the block diagonal of $F_x$,
and a second evolution preserve its positivity. Contracting against
the stacked $v_x$ gives a nonnegative sample sum, including repeats.
Half weights and linear combinations of tests can enter the endcaps.

[GramIntegral](GramIntegral.lean) only requires integrability of the
diagonal and of the kernel on two independent samples. For a probability
law $\mu$, let $D=\int f(x,x)\,d\mu(x)$ and $I=\iint f(x,y)\,d\mu(x)d\mu(y)$.
The expected sum over $n$ independent samples is nonnegative, hence
$nD+n(n-1)I\ge0$. If $I<0$, any integer $n>1+D/(-I)$ contradicts
this inequality. [The paired integral theorem](GramEvolution.lean) combines the results.
The proof uses no joint choice of eigenvectors or measurable square roots.

## Support of the retained trace

[TraceStrip](TraceStrip.lean) uses the actual two-link Wilson kernel and
the local log weight $L_k$ of [LocalTrace](LocalTrace.lean).
Assign to each site the real trace of its twelve diagonal entries times
$u/4$, subtracting $6\log 2$. Set $r=2+2k$.
Shrink the two coordinate intervals $[0,\lfloor N/2\rfloor)$ and
$[\lfloor N/2\rfloor,N)$ by $r$ at each end. Denote the interior sums
by $L_+,L_-$ and the sum on their complement by $S$. Then

$$
L_k=L_++L_-+S,\qquad
e^S e^{L-L_k}=e^{-L_+}e^{-L_-}e^L .
$$

For even $N$ the cuts are the two reflection planes. Each interior
sum uses only fine links starting strictly inside its half, including
the second link of each coarse transport. The strip has at most
$4rN^3$ sites and reads coarse links with both ends in the enlarged
strip of radius $2r$. The explicit bound is

$$
|S|\le4rN^3\left(3|u|(16+8192(511/512)^k)+6\log 2\right).
$$

## Reflection of the actual half factors

[TraceMirror](TraceMirror.lean) implements reflection through fine time zero.
On the odd fine sites $2x+1$ it induces $x_3\mapsto-1-x_3$.
A time link is inverted at its reflected endpoint. On the two-hop path
this reverses both orientations and the order of the two matrices.
For the original hopping convention the antiperiodic sign starts at the
cut. [TraceHop](TraceHop.lean) gives $c'_3=-2-c_3$, $c'_i=c_i$ for
$i\ne3$. Reflection takes the time hop to its adjoint.

[TraceSpin](TraceSpin.lean) swaps spin indices $0,2$ and $1,3$ and
uses the signs $(1,1,-1,-1)$ of the two chiral pairs. Write $p$ for
the combined site and spin permutation, $s_i$ for the sign, $R$ for
the link reflection and $H$ for the Hermitian Wilson matrix. Then

$$
s_i s_j H_{c'}(RU)_{p(i)p(j)}=-H_c(U)_{ij}.
$$

[TraceEven](TraceEven.lean) proves equivariance of the local polynomial
under this transformation. Its dependence on $H^2$ removes the overall
minus sign. The two endpoint signs cancel on diagonal entries.
[TraceCut](TraceCut.lean) moves the seam back by the site signs of the
port. This proves independence of the local site trace from *all* four
cut coordinates. Neither step requires a lower spectral bound.

For even $N$, [TraceSwap](TraceSwap.lean) proves $L_-(U)=L_+(RU)$
and $S(RU)=S(U)$ at any polynomial order and any cut. Let
$h(U)=\exp(-L_+(U))$. [TraceLaw](TraceLaw.lean) constructs the finite
measure with density $e^S$ relative to the input law. Its null events are exactly those of the input law.
In particular, strict positivity of the finite vacuum integral is preserved.
The same file proves the
following identity for the actual heat schedule, with $F_u$ the
perturbed unnormalized reading of an arbitrary insertion.

$$
\int e^{L-L_k} F_u\, d(e^S\mu)
=\int h(U)\,h(RU)\,e^L F_u\,d\mu.
$$

## The doubled gauge integral

[Plaquette reflection](MirrorFace.lean) keeps the two-link convention.
A space-space face is reflected at its original base point. An ordered
space-time face is carried to a conjugate of the inverse plaquette
based at the reflected upper endpoint. The real trace in the fundamental
representation is preserved, so both the cutoff and its exponential
Wilson factor agree.

[The decomposition](MirrorGauge.lean) partitions independent oriented
links. Spatial links based at $0,N$ are shared. Spatial links at
$0<t<N$ and time links based at $0\le t<N$ belong to the positive
side. Draw three independent copies $G,X,Y$ from the original product
Haar law. Read the shared links from $G$, the positive links from $X$,
and all other links from $RY$. This spliced field $U(G,X,Y)$ has
exactly the input law, and reflection exchanges $X,Y$. The proof
uses right invariance and inversion invariance of probability Haar
on the compact noncommutative group.

Each nontrivial ordered face has its time direction last when it
contains one. The product over faces therefore splits with no crossing
factors. Let $W_0(G)$ be the product over shared faces and $W_+(G,X)$
the product over positive faces. With the interior factor $h$ above,

$$
W_\beta(U)h(U)h(RU)
=W_0(G)\,[W_+(G,X)h(X)]\,[W_+(G,Y)h(Y)].
$$

For a reading continuous on the regular set, identifying it with
the mixed evolution on configurations of nonzero Wilson weight
suffices for positivity. Absorb the two square-bracketed scalars into
the corresponding vectors $v_X,v_Y$ before the sample sum. Multiply
by $W_0(G)\ge 0$ and integrate over the shared links. Compactness
of the regular set gives integrability also for the diagonal sample.
No condition on the values at excluded links is required.

## Time reflection on the physical Fock space

[TimeFrame](TimeFrame.lean) combines $\gamma_3\gamma_5$ with the
site reflection and the sign moving the reflected antiperiodic seam
back to the original cut. The resulting real unitary $U$ satisfies
$U H(RX)U^*=-H(X)$ and $UJU^T=J$. It swaps the two chiral reference
spaces and the two time halves. Its overall sign drops out of all
four identities. We use an additional minus sign for a cut in the
second half to orient the odd channels.

Let $P$ project onto coarse times $0\le t<N/2$, $Q=1-P$, and
$H$ be the Wilson operator of the spliced field of the preceding section.
[PlaneSpin](PlaneSpin.lean) proves that the trace of $PHP$ vanishes
for every gauge field. This removes the scalar in the particle-hole
transformation. [PlaneTransfer](PlaneTransfer.lean) proves

$$
d\Gamma(H)=
\theta_U\big(d\Gamma(PH(Y)P)\big)+d\Gamma(PH(X)P)
+d\Gamma(QHP)+d\Gamma((QHP)^*).
$$

Both fine links of every retained forward hop lie in the same
open half. The proof includes the reverse hops and uses no regularity
restriction. [SeedSplit](SeedSplit.lean) gives the corresponding
exact sum $\theta_U(R)+R$ for the pair seed, where $R$ uses $PJP$ and
the original filled reference. [CloudTransfer](CloudTransfer.lean)
proves nonnegativity of the integrated reference matrix element
when the crossing terms are a sum of matched odd pairs and the
insertion is a reflected pair of fixed parity. It keeps the complex
phase of each pair and the order of the two exponentials.

## The two crossings

Write $N=2h$, $x$ for a coarse site and $f(x)=2x+1$ for its fine
base point. In the following formulas $U$ denotes the one-particle
unitary, $X,Y$ are the two positive copies, and $G$ supplies the
shared links. Set $c$ equal to the time component of the seam and
$\sigma_c(t)=-1$ at $t=c$, $+1$ elsewhere. Write $E(t)$ for the
site sign moving the reflected seam to the original cut and $g$ for
the additional orientation sign, $+1$ at $c<h$ and $-1$ at $c\ge h$.
[BoundarySeam](BoundarySeam.lean) proves both endpoints

$$
g E(0)=\sigma_c(N-1),\qquad g E(h-1)=-\sigma_c(h-1).
$$

[CrossSpin](CrossSpin.lean) cancels all diagonal and spatial
terms in $QHP$. [CrossLinks](CrossLinks.lean) and
[CrossEntry](CrossEntry.lean) evaluate each remaining hop separately.
Define the following site-diagonal operators on the physical spin
and adjoint colour basis.

$$
\begin{aligned}
A(X)_x &=
{\bf 1}_{x_3=0}\,\tfrac{1-\gamma_3}{2}\otimes
\operatorname{Ad}\!\left(X(f(x)-e_3,3)^{-1}\right),\\
B(X)_x &=
{\bf 1}_{x_3=h-1}\,\tfrac{1+\gamma_3}{2}\otimes
\operatorname{Ad}\!\left(X(f(x),3)\right).
\end{aligned}
$$

The product at the lower end is ordered $Y^{-1}X$.
At the upper end the fine product is $XY^{-1}$, and its adjoint
in the backward hop gives $YX^{-1}$. [CrossBlock](CrossBlock.lean),
[CrossProjector](CrossProjector.lean) and
[CrossPhysical](CrossPhysical.lean) give the resulting exact identity

$$
 QHP=-U A(Y)A(X)^* - U B(Y)B(X)^* .
$$

It also holds at $N=2$, where the two summands have overlapping support.
[CrossChannel](CrossChannel.lean) expands each product by columns.
For the same column of $A(Y),A(X)$, denoted $v,w$, the contribution to
$d\Gamma(QHP)+d\Gamma((QHP)^*)$ is

$$
 i\,\theta_U(a(v))a(w)+i\,\theta_U(a^*(v))a^*(w).
$$

Here $a^*$ creates and $a$ removes a particle. The sign of the second
hopping term follows from anticommuting operators on disjoint halves.
The same calculation applies to $B$.

## Finite reflected inequality

[RawTheta](RawTheta.lean) proves that a raw gluino source with
coefficient vector $v$ is taken to the raw source with coefficient
$iJU\bar v$. In particular, the reflected field at a site is
obtained with the same spin, seam and colour conventions as the
generator. Reflection preserves the product order and conjugates the
coefficients. [WordPair](WordPair.lean) forms a finite linear combination
$F$ of ordered words of fixed parity $b$ supported in $0\le t<h$.
Each continuous coefficient may use positive and shared links. The
test is $i^b\theta_U(F)F$ with $b=0$ or $1$.

[PlaneLayer](PlaneLayer.lean) and [PlaneIntegral](PlaneIntegral.lean)
put the two half weights into the two insertion factors, integrate
the full complex matrix element over both independent copies, and
then integrate over the shared links with nonnegative weight.
For every even $N$, real coupling, admissible cutoff, seam, $u\ge0$
and polynomial order $k$, `physical_thermal_nonneg` proves

$$
0\le \int W_\beta(X)h(X)h(RX)\,
\operatorname{thermalReading}_u(i^b\theta_U(F)F)\,dX .
$$

The order here is the complex positive cone, so the integral is
real as well as nonnegative. At the heat schedule,
`physical_heat_nonneg` gives the same inequality for the normalized
heat moment on the **strip-tilted** law $e^S W_\beta\,dX$, using
[the vacuum identity](Thermal.md). Neither result assumes a lower
bound on the physical excitation energy.

## Remaining comparisons for Step 05

The [zero-index probability](ZeroSector.md) is now controlled at the massive comparison scale. Paired small singular values in that sector still require an estimate.

The [mass estimate](MassBounds.md) still has to be proved on the
specific law used in the comparison. The target law uses $W_\beta\,dX$.
One must bound the change of the normalized marked observables on
removing the strip and match the continuum tests, including the
field renormalizations. The shrinking volume fraction of the strip
leaves an extensive bound in the three tangential directions.

## Quantitative error on the target at the original seam

Write $\mu$ for the original Wilson measure, $R=e^S$ for the strip
density, $M_O$ for the oriented massless amplitude with the paired
insertion $O$, and $V=M_1$. At the target seam let $q$ be
`Paper.expectation` of $O$. [StripCorrection](StripCorrection.lean)
and [StripCenter](StripCenter.lean) give, for **every** complex number $z_0$,

$$
\Delta=\frac{\int (R-z_0)(M_O-qV)\,d\mu}{\int R V\,d\mu},
\qquad
q+\Delta=\frac{\int R M_O\,d\mu}{\int R V\,d\mu}.
$$

No inverse vacuum at a single configuration enters this formula.
Constant parts of the strip density cancel exactly. Its fluctuations
can still correlate with the marked insertion.

For words of length at most $k$ and continuous positive-half
coefficients satisfying $\sum_i |c_i(X)|\le A N^a$ uniformly, assume
the integrated mass polynomial for **$R\mu$** has no zeros in
$|z|<N^{-d}$. Choose any nonnegative integer $r$ and write

$$
p=2(a+(d+5)k)+r,\qquad
\varepsilon_p=\exp(196686/N^{p+1})-1.
$$

For $N$ even, $N\ge6$, $\log N\ge p+d+14$ and
$2eN^p\varepsilon_p\le 1$, there is a real $z\ge0$ with

$$
N^r |z-(q+\Delta)|\le
2A^2 e(1+e) N^p\varepsilon_p .
$$

[WordMass](WordMass.lean) bounds the two coefficient sums on the two
reflected arguments, preserving the unit norm of the spin and seam
phase. [WordComparison](WordComparison.lean) estimates a general
test with the Gaussian perturbation inserted. [WordRate](WordRate.lean)
uses the disk to choose the comparison mass $N^{-(d+5)}$.
[StripUniform](StripUniform.lean) proves the right side tends to zero
uniformly for the stated class along any sequence of growing lattices.
This leaves the disk estimate itself and control of the connected
quantity $\Delta$ on the physical trajectory.

## The actual field products

[FieldReflection](FieldReflection.lean) computes the conjugation on
`Paper.latticeField`. The chiral scalar changes chirality
and retains the subtraction of six. At the opposite seam the gluino
phase changes on the last positive slice. A time plaquette reflects to
a shifted inverse plaquette with transport. Omitting that transport
would change the finite operator.

[FieldProducts](FieldProducts.lean) proves `heat_field_products_nonneg`
for a finite sum of ordered products with common total parity, arbitrary
parity-preserving complex mixing matrix, and continuous positive-half
coefficients (shared links allowed). The sites need only be on the
positive half, and repetitions are allowed. Its `fieldProduct_ofFn`
identifies each direct product with the integrand insertion in
`latticeCorrelation`. Positivity holds for the normalized heat reading
on the tilted law, using the actual Wilson crossing.

## The connected response on the original family

[StripFlow](StripFlow.lean) uses the physical time seam. Write
$S=\sum_x S_x$ for the sum of the local trace over the common strip,
$d\mu_t=e^{tS}d\mu$, $Z_t(m)=\int P_U(m)\,d\mu_t$ and
$q_t=\int M_O\,d\mu_t/Z_t(0)$. The laws have the same null sets
and $Z_t(0)>0$ for every real $t$. [TiltDerivative](TiltDerivative.lean)
differentiates under the integral at each fixed lattice size.
[TiltConnected](TiltConnected.lean) and [StripResponse](StripResponse.lean)
give the following identities for arbitrary constants $a_x$.

$$
R_x(t)=\frac{\int (S_x-a_x)(M_O-q_tV)\,d\mu_t}{Z_t(0)},
\qquad
\Delta=\int_0^1\sum_{x\text{ in strip}}R_x(t)\,dt .
$$

[TraceIncrement](TraceIncrement.lean) splits the trace before the $u/4$
factor into increments of radius $4+2j$ bounded by $192(511/512)^j$.
It also sums a separate estimate with a different strip per increment.
The common strip in the heat identity is unchanged.

[MassSlope](MassSlope.lean) proves the following identity for $m>0$,
where $d_i$ are the eigenvalues of $D^*D$, including zero.

$$
2mP'_U(m)=P_U(m)\sum_i\frac{(1-d_i)m^2}{d_i+(1-d_i)m^2},
\qquad Z_t'(m)=\int P'_U(m)\,d\mu_t .
$$

Nonnegative coefficients give $Z_t(m)-Z_t(0)\le mZ_t'(m)$.
Thus $2mZ_t'(m)\le Z_t(m)$ implies $Z_t(m)\le2Z_t(0)$ and a
zero-free open disk of radius $m$. For growing lattices the existence
of an inverse-power disk and that of an inverse-power slope test are
equivalent, allowing a change in exponent.

[SignComparison](SignComparison.lean) divides the positive heat
numerator by the massless tilted vacuum. This eliminates a separate
denominator error. For the test bound in [SignCriterion](SignCriterion.lean)
with cost $AN^p$, assume $0<m\le1$, $m^{-1}\le N^d$,
$\log N\ge p+d+9$, $N\ge393372$, heat positivity,
$2mZ_1'(m)\le Z_1(m)$ and $|R_x(t)|\le C(\log N)^q/N^4$ for every
strip site and $0\le t\le1$. There is a nonnegative real $z$ with

$$
|z-q_0|\le
\frac{786744 A+16C(\log N)^q+24576 C(\log N)^{q+2}}{N}.
$$

[StripPower](StripPower.lean) checks the logarithmic losses and the
limit. Neither the slope test on the tilted vacuum nor the response
estimate for the physical families has been established here. Proving
them, or a direct comparison along the retained flow, is essential.

## A finite family with renormalizations and both parities

Take length at most $k$, coefficient sum at most $AN^e$ in absolute
value, and row sums of the mixing matrix at most $RN^a$, $R\ge1$.
[FieldCost](FieldCost.lean) pays $12RN^a/m$ per field on either side.
[FieldSign](FieldSign.lean) therefore uses the preceding estimate with
$A$ replaced by $(A(12R)^k)^2$ and $p=2(e+(a+d)k)$.
[FieldUniform](FieldUniform.lean) gives a common threshold for each
precision, without assuming convergence of the original moments.

[FieldParity](FieldParity.lean) kills the cross terms between different
fermion parities already in the Berezin integral. For the sum of the two
diagonal forms [ParityUniform](ParityUniform.lean) uses half the tolerance
on each block, with the slope test shared and the response bound checked
for each block separately. It also gives the exact finite sum for
`Paper.latticeCorrelation`. The absolute coefficient sum for spacing
$a$ and period $D=Na$ is bounded by $D^{4k}$ times the largest absolute
test value on the finite lattice. This estimate concerns fixed period.

## Ordered families and the continuum labels

[FieldAdjoint](FieldAdjoint.lean) moves the reflected factors to the
right and reverses their order. The graded phase is then a factor of
$-i$ for each fermionic letter on the reflected side.
[FieldOrientation](FieldOrientation.lean) identifies the spin factors
in the conventions of the target. The mixing matrix can fail to
intertwine the two conjugations. A temporal plaquette introduces a
second error from a shift by one fine link and a parallel transport.
[FieldTensor](FieldTensor.lean) and [FieldFamily](FieldFamily.lean)
keep these errors inside the signed normalized comparison, and prove
the tensor identity for compatible mixing with spatial rows and
bilinears. The finite family can mix ranks and parities.

The reflected time coordinate is $-a-x_3$ for spacing $a$.
[FieldOrdered](FieldOrdered.lean) gives a compactly supported ordered
Schwartz test. [FamilySign](FamilySign.lean) specializes the finite
sign bound to the actual family, subject to the displayed support,
growth, mass and response estimates.

[LatticeBox](LatticeBox.lean) and [FamilyCompact](FamilyCompact.lean)
remove the absolute weight hypothesis for a fixed compact family.
A function bounded by $B$ and supported in the coordinate box of radius
$R$ has total sampled weight at most $B(2R+a)^{4k}$, uniformly in
the period.

For a fixed ordered pair of positive-time tests, the normalized
translation differences have common compact ordered support and bounds
on all derivatives. [FieldShift](FieldShift.lean) constructs their
absolutely summable superpositions. [FieldBanach](FieldBanach.lean)
uses uniform boundedness on the coefficient space. Thus bounded
readings on each fixed ordered test give a uniform bound on the
normalized differences. [FieldMoving](FieldMoving.lean) controls the
moving test by a constant times the spacing. [FieldSchwinger](FieldSchwinger.lean)
passes the corrected form to the sector average assuming the specified
fixed-test convergence. Convergence of the orientation error, the mass
and response estimates, and the construction of the limiting family
remain independent tasks.

[FamilyCriterion](FamilyCriterion.lean) combines the chiral and
reflection calculations. Its finite result assumes the index condition
on the original law, the [uniform even moment bound](ChiralMass.md)
on the tilted law, polynomial row growth, and a single-site connected
bound on both parity blocks throughout the interpolation. The ordered
family itself supplies the uniform absolute weight estimate. The
averaged Schwinger conclusion additionally uses fixed-test convergence,
a diverging period and a vanishing orientation error.

## Fixed periods and overlapping time projections

[BroadCriterion.lean](BroadCriterion.lean) proves a second implication,
`broad_separated_nonneg`, with different inputs. Each positive-half word
can have arbitrary rank, including zero. Its compact smooth profile is
supported on tuples of distinct four-dimensional positions with time
coordinates in $(0,R]$. There is no strict time ordering. The aperture
condition is $N a\ge 2R+\delta$ eventually, for some $\delta>0$.
This permits a fixed physical period as well as a diverging one.

Take positive spacings converging to zero, eventually even sides, the
opposite cut and a fixed allowed cutoff. The hypotheses on the trajectory
are as follows.

* The renormalization rows preserve fermion parity and their absolute sums
  grow at most as $A N^p$.
* On the law with the strip included, at mass $m=N^{-(d+3)}$ an event
  carries at least $N^{-q}$ times the massive weight of the zero-index
  sector and satisfies $\operatorname{Tr}(1-D^*D)^{N^{2d}}\le1/2$ almost
  everywhere. [NeutralSlope.lean](NeutralSlope.lean) converts the
  [neutral comparison](ZeroSector.md#improved-conditional-radius) to
  $2t Z'(t)\le Z(t)$ at $t=N^{-(d+\lceil q/2\rceil+4)}$. Indeed
  $4t\le m/(64 N^{\lceil q/2\rceil})$ for $N\ge256$, so the positive
  coefficients and the ratio bound $19/10$ give this derivative bound.
  No divisibility-by-four hypothesis on the index is used here.
* For both parity blocks the absolute connected response at each strip
  site is at most $C(\log N)^b/N^4$ throughout the interpolation.
* The original lattice correlations converge on each fixed compact
  smooth test supported on distinct points with $|x^3|\le R+\delta/4$.
  Their limiting functional is denoted by $W$.
* The signed orientation difference tends to zero. For rows intertwining
  the reflected adjoint and mixing only into spatial labels, the exact
  finite identity discharges this last condition.

Under these hypotheses, for any finite family of such words,
$$
 0\le \sum_{i,j}
 \left(\prod_s \operatorname{adjointFactor}(m_{is})\right)
 W\left(\operatorname{pairedLabels}(m_i,m_j),
        \operatorname{pairedTest}(0,f_i,f_j)\right).
$$
The inequality in the complex order includes vanishing imaginary part.
Complex coefficients can be included in the profiles themselves.

[BroadWindow.lean](BroadWindow.lean) gives eventual half support and a
common sampled weight bound. [BroadReflection.lean](BroadReflection.lean)
controls the original finite expectation. For the moving reflection
translate all reflected arguments by the same amount in $[0,\delta/4]$.
[BroadPair.lean](BroadPair.lean) constructs the compact set swept out
by these tests. [BroadSeparated.lean](BroadSeparated.lean) proves
that the whole set avoids coincidences. The positive and negative
halves have opposite time signs, and the transformations inside each
half are injective. [BroadShift.lean](BroadShift.lean) restricts the
sequence to a tail that stays in this compact set. The Banach argument
for the normalized differences now uses boundedness on fixed tests there.
[BroadLimit.lean](BroadLimit.lean) takes the finite sum of these estimates
and removes the moving reflection from the limiting tensor.

The fixed-test input includes simultaneous times at distinct spatial
positions. The strictly ordered convergence in the target alone does
not supply this input. The proof concerns the time direction. Bounds
on the actual trajectory, the other directions and the general temporal
plaquette orientation error remain open.
