# From the native occupied state to ordered gluino insertions

The raw source is taken from the repository's
[occupied-ket calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ad1fa1d2fef8e1e3b09eb80f4c2c5f70e718ecaa/n1/research/native_referee_source_packet118_20261230/PR1639-actual-Flow-occupied-ket-to-target-Berezin-full-source-CAR-annihilator-proof-dec30.md).
Here the derivation uses the right derivative of `Paper.Duality` and
determines the top coefficient by evaluating the reference sea.
All formulas below are finite dimensional. The inner product is linear in
its second entry. The seam can be placed at any chosen cut. We use the
two-link transport and the Grassmann coordinates of `Paper.Target`.

## 1. The two boundary equations

[PhysicalKernel.lean](PhysicalKernel.lean) works with the **positive**
spectral projection $P$ of the Hermitian Wilson matrix $H$, the reference
projection $Q=(1+\gamma_5)/2$, and the real structure $J=C\gamma_5$.
At every regular background,

$$
\begin{aligned}
J^T&=-J, & J^T J&=1, & J^\dagger J&=1,\\
P^T J&=JP, & Q^T J&=JQ, & \operatorname{tr}Q&=6N^4,\\
J(P-(1-Q))&=CD, &&& J(Q-(1-Q))&=C.
\end{aligned}
$$

For the following calculation write $a^*(v)=\sum_i v_i\,\mathrm{put}_i$,
$a(v)=\sum_i v_i\,\mathrm{takeF}_i$. The port's
$\mathrm{remove}(v)$ equals $a(\bar v)$. The bare field is the linear
operator $L(v)=a^*(Jv)-a(v)$. Its anticommutator with $L(w)$ is
$-v^T Jw-w^T Jv=0$, so it extends to an algebra map on the Grassmann
algebra. The auxiliary boundary operator in [Boundary.lean](Boundary.lean) obeys

$$
\begin{aligned}
B_R(v)&=a(Jv)+L(JRv)\\
      &=a(Jv)-a(JRv)-a^*(Rv),\\
\{B_R(v),L(w)\}&=v^T J^T Jw=v^T w,\\
B_P(v)-B_{1-Q}(v)&=L(CDv).
\end{aligned}
$$

On the occupied lines the ket is killed by $B_P(v)$ and the bra by
$B_{1-Q}(v)$. Moving the latter across a word produces the **right**
Grassmann derivative. If $F(x)=\langle\Omega_Q,L(x)\Omega_P\rangle$,

$$
F(\partial_p^R x)=
\langle\Omega_Q,L(x)B_{1-Q}(e_p)\Omega_P\rangle
=-F\left(x\sum_q(CD)_{qp}\theta_q\right).
$$

[RightCAR.lean](RightCAR.lean) keeps the right tail during this induction.
[SourceUniqueness.lean](SourceUniqueness.lean) multiplies by the inverse
Grassmann exponential with kernel $-CD$. The new functional kills every
right derivative. A word missing $p$ is the derivative of that word times
$\theta_p$. The words containing every generator belong to the top line.
Consequently

$$
F(x)=F(\mathrm{top})\,\mathrm{berezin}(\mathrm{gaussian}(CD)x).
$$

This works at singular $D$ and for repeated generators, without any
restriction on parity. [MarkedPolynomial.lean](MarkedPolynomial.lean)
also proves that pair-source differences span every even word.

## 2. Fixing the orientation across ranks

Use the canonical state $\Omega_P=\mathrm{lineOp}(P)\,\mathrm{pairWave}(J)$.
[SeaScalar.lean](SeaScalar.lean) proves
$\langle\mathrm{pairWave}(J),\Omega_P\rangle=\|\Omega_P\|^2=1$
by the determinant identity for the filled state.
[TopScalar.lean](TopScalar.lean) proves that any linear map $T$ annihilating
$L(v)\psi$ for all $v,\psi$ satisfies

$$
T\psi=\langle\mathrm{pairWave}(J),\psi\rangle\,T(\mathrm{vacuum}).
$$

Choosing $v=J^\dagger e_i$ replaces creation by annihilation and reduces
the number of occupied slots by two. This applies to $T=L(\mathrm{top})$
because $\mathrm{top}\,\theta_p=0$. Thus $F(\mathrm{top})$ has the
same value for all $P$. Evaluate at $P=Q$, with $x=1$, to obtain
$1=F(\mathrm{top})\,\mathrm{massIntegral}(N)$.
[Calibration.lean](Calibration.lean) and [PhysicalReading.lean](PhysicalReading.lean)
give the oriented formula for arbitrary $x$,

$$
\boxed{\mathrm{massIntegral}(N)\,
\langle\Omega_Q,L(x)\Omega_P\rangle
=\mathrm{berezin}(\mathrm{gaussian}(CD)x).}
$$

For $x=1$ the overlap equals the signed Pfaffian ratio
$\mathrm{gluinoIntegral}(\mathrm{cut},U,0,0)$.
The proof never cancels that ratio. It can vanish when the ranks differ.

## 3. From the port's actual initial state

[NativePhase.lean](NativePhase.lean) uses independence of the pairing
from the auxiliary unit vector. The two endpoint evaluations in each
difference are identical. This gives zero cost and zero integrated phase
for the initial state. [NativeSea.lean](NativeSea.lean) proves norm one
using the exact compatibility of the Wilson projector with the constant
pairing. Hence the normalization in `Spire.changeM` disappears on its
admissible support.

[Colour.lean](Colour.lean) uses the one-particle map $V$ obtained by
spreading $i\,\mathrm{basis'}$ over sites and spin. The factor $i$ cancels
the negative sign in the symmetric invariant form. With identical cuts,

$$
VV^\dagger=1,\quad V^\dagger V=1,\quad
VJV^T=\mathrm{Cfield},\quad
VQV^\dagger=\mathrm{cutM}(\mathrm{upperP}),\quad
VPV^\dagger=\mathrm{occP}.
$$

[FockTransport.lean](FockTransport.lean) applies the exterior-power signs
in the tensor reindexing. [ReturnMap.lean](ReturnMap.lean) moves the
antiperiodic seam by the quantized sign change on **both** legs.
[NativeRows.lean](NativeRows.lean) identifies the two vectors in target
coordinates. For the vacuum it also works directly with the original
inner product of `mateK` and `changeM`. The hypotheses are the native
size bound `roundZ ≤ size` and `Guard` on the fine gauge field.

## 4. Scope of the integral statement

[NativeDensity.lean](NativeDensity.lean) expands the right hand side of
`Paper.bareDensity` with its parameters separate. Its `firstM` is the
odd scale one. The hard mask with $0<t$ and $2t\le\delta$ implies
`Guard` at the native tolerance $\delta$. The action is the exact
[flow action](GaugeAction.md) with its residual. The orientation
constant cancels **after** integration. This identifies the finite
ordered position sum with `Paper.latticeCorrelation` for the sharp
action at the specified coupling and mixing matrix.

The expansion is checked independently of the full `Paper.Flow` import.
Connecting the named history to these parameters, controlling the
propagated insertions under successive block transformations, obtaining
a common limit and controlling the change to the fixed smooth cutoff
are still required for Step 14. No physical spectral gap is used.

## 5. Bounds on unnormalized insertions

[RawBound.lean](RawBound.lean) uses
$A=L(e_i)$, $A^2=0$ and $A^*A+AA^*=2$.
Thus $(A^*A)^2=2A^*A$ and $A\ne 0$. The $C^*$ identity gives
$\|A\|=\sqrt{2}$. This bound is independent of the rank and volume.

[FieldBound.lean](FieldBound.lean) counts two unit entries of
$C(1\pm\gamma_5)/2$, three colours and the constant subtraction
in the target bilinear. The plaquette coefficient in each strength
component has modulus at most one. Hence

$$
\begin{aligned}
\|L(\mathrm{bilinear})\|&\le 2\cdot 3\cdot 2+6=18,\\
\|L(\mathrm{strength})\|&\le 3\sqrt{2},\\
\left\|L\!\left(\prod_{j=1}^k\sum_m Z_{l_jm}
 \mathrm{latticeField}(x_j,U,m)\right)\right\|
 &\le \prod_{j=1}^k\left(18\sum_m|Z_{l_jm}|\right).
\end{aligned}
$$

[UniformMarks.lean](UniformMarks.lean) includes arbitrary joint position
tests and bounds the integral of the absolute insertion by its uniform
bound times the integral of the nonnegative gauge density. A small
fermion vacuum denominator can still amplify this estimate.

## 6. One step with a marked input

[MarkedKet.lean](MarkedKet.lean) takes the adjoint of the coordinate map
back to the native Fock space after the insertion. The contraction against
`mateK` is exactly `bareReading`. [Beam.lean](Beam.lean) applies
`Spire.shuttle` to an arbitrary vector. The exponential of the scale
generator preserves the reference line. Its eigenvalue there is nonzero
because the opposite exponential gives an inverse. The normalization in
the scale change cancels that eigenvalue.

[GaugeBeam.lean](GaugeBeam.lean) averages over a finite nonempty family of
joint backgrounds, each satisfying `JointB`, and uses the original
`RG.StepData` transition density. At fixed fine configuration the integral
over the coarse configuration and auxiliary labels preserves the input
contraction. [ScalarStep.lean](ScalarStep.lean) proves the scalar Fubini
identity from integrability of the fine contraction and the kernel bounds.
The vector-valued Fubini statement separately requires joint integrability.

[OrbitMark.lean](OrbitMark.lean) pushes the orbit measure back to
the target gauge link measure. For a tame insertion and the size and
cutoff hypotheses of Section 4, `first_marked_step` identifies the
double integral of the transferred contraction with the sharp lattice
integral divided by `massIntegral`. Only `JointB`, the prescribed scale
and size bounds and the `StepData` kernel conditions are required of
the transfer. The left side integrates the scalar contraction over the
fine orbit first.

## 7. The forest and the actual smoothing budget

[RoofMark.lean](RoofMark.lean) removes the factor of two in Section 4
when the smoothing data are available. Let the budget threshold be at
most the threshold used by the smoothing map. On the bare support no
site is flagged at that larger threshold. The locality condition
`Roof.lamp` fixes every link, and `Roof.paid` supplies the guard.
The upper bound on the bare threshold comes from the two budget
inequalities and `Grasp.baseY`.

[ForestMark.lean](ForestMark.lean) uses the original `Forest` type,
`seine`, `scaleZ` and `city`. On an input `denZ` its integrand and its
vector integral agree by definition with `Scree.integrated` and
`Scree.stove`. The joint background bound has exactly the form of
`RocketV.pose`. [ForestLaw.lean](ForestLaw.lean) uses this transfer on
the initial marked ket. After contracting inside the integral, the
vacuum is nonzero and the normalized ordered reading, including an
arbitrary joint position test, equals the sharp `latticeCorrelation`.
For a history the inputs are the two adjacent smoothing maps, the
bounds of `smooth` and `regular`, the kernel and the size estimates.
The proof here takes these data separately.

## 8. Normalization on the orbit trajectory

[OrbitVacuum.lean](OrbitVacuum.lean) proves equality of the empty
marked vector and the bare vector **before** contraction. The coordinate
map preserves inner products, so pulling back the identity source gives
the starting ket. [OrbitEnvelope.lean](OrbitEnvelope.lean) proves
bounded measurability on each finite lattice. On the closed collar it
uses continuity of the physical spectral projector, then extends by zero.

Start with this vector with a tame insertion at level $k$ and apply the
block steps down to $i$. [OrbitEvolve.lean](OrbitEvolve.lean) and
[OrbitReading.lean](OrbitReading.lean) prove conservation of its integral
against the vacuum bra if each step preserves envelopes and that integral.
[OrbitIdentify.lean](OrbitIdentify.lean) identifies the empty trajectory
almost everywhere with any solution of the same recursion with the bare
endpoint. For the forest average, a change to the input on a null set
leaves the output unchanged at **every** coarse configuration.
[OrbitLadder.lean](OrbitLadder.lean) uses the partition function of this
solution to normalize arbitrary ordered columns and their joint tests.
The resulting lattice action is the sharp flow action at the fine coupling.

## 9. Total variation and positivity

For a vector density $v$ set $D(v)=\int |\langle\mathrm{mateK},v(u)\rangle|\,du$.
The integrals use the orbit measures at their respective scales.
[OrbitNorm.lean](OrbitNorm.lean) contracts the forest integrand pointwise.
For a jointly integrable vector transfer the one-step estimate is

$$
\begin{aligned}
D(v_i)
&=\int ds\left|\int du\,T(u,s)\langle\mathrm{mateK},v_{i+1}(u)\rangle\right|\\
&\le\int du\,|\langle\mathrm{mateK},v_{i+1}(u)\rangle|\int ds\,T(u,s)
=D(v_{i+1}).
\end{aligned}
$$

Here $T$ is the actual nonnegative normalized gauge density.
[OrbitVariation.lean](OrbitVariation.lean) iterates the inequality with
constant one. [OrbitMass.lean](OrbitMass.lean) defines $Z(m)$ using the
same sharp gauge law and the massive gluino. For the empty source,
$D(v_k)=Z(0)>0$. Conservation of the integral and the triangle inequality
force $Z(0)\le D(v_i)\le Z(0)$. [OrbitPositive.lean](OrbitPositive.lean)
and [OrbitBudget.lean](OrbitBudget.lean) integrate the nonnegative
difference between the norm and the real part. Its integral is zero, so
the vacuum projection is real and nonnegative almost everywhere at each
level. This assertion concerns the scalar projection.

For the column with rows $l_j$ of the field matrix $Z$ and $0<m\le1$,
the same lemmas give

$$
\frac{D(v_i^{\rm column})}{Z(0)}
\le \frac{Z(m)}{Z(0)}
\prod_j\sum_f |Z_{l_jf}|
\begin{cases}
6/m+6 & f\text{ is a bilinear},\\
3/\sqrt m & f\text{ is a strength}.
\end{cases}
$$

The comparison mass is auxiliary. No mass is added to the recursion
or to its normalization. The inequalities still require control of the
microscopic partition ratio and renormalized rows as the mesh changes.
The abstract iteration takes the one-step envelope and contraction bounds
as inputs. A fixed-period cutoff limit also needs approximation by
observables at retained levels and comparison with the smooth Wilson law.

## 10. The mesh used by the native flow

[ForestEnvelope.lean](ForestEnvelope.lean) discharges joint integrability.
Measurability of the two smoothing maps and the radius inequalities give a
measurable joint background via `Skye.brake`. The heat estimate
`Girt.heat_k` treats the fine vector with the genuine fermionic operator.
The gauge density is bounded and nonnegative. Finite summation over
forests followed by marginalization preserves the envelope.

[ForestStep.lean](ForestStep.lean) identifies the output on a Gram
density with `stove`. [ForestMesh.lean](ForestMesh.lean) uses the mesh
operator with lag $k-1-i$, the fine gluino and the prescribed smoothing
maps. Its estimates take the roof, size and joint background bounds
from the corresponding three projections of the smoothing data.
[ForestVariation.lean](ForestVariation.lean) proves total variation
contraction for this operator.

[MeshReading.lean](MeshReading.lean) applies Sections 8 and 9 with those
operators. It allows an arbitrary sequence of wave matrices and
couplings, subject to the displayed recursion with the same sequence.
In particular the partition is nonzero, the scalar vacuum projection
is nonnegative almost everywhere, and every ordered correlation is
given by the sharp lattice functional at the fine coupling. The proofs
take these data explicitly. They leave open the approximation of the
propagated marked vectors by the retained test algebra, the bounds
uniform in the depth, and the comparison at the physical regulator.

## 11. Common ultraviolet limits for scalar gauge tests

[MeshPath.lean](MeshPath.lean) packages the finite mesh data used in
Section 10. The record includes the bare endpoint and each almost
everywhere recursion, with the chosen fine gluino and the lag
$k-1-j$ in the gauge operator. It has no positivity, integrability,
partition lower bound or convergence field.

At an observing level $i$ write $v_i$ for the unmarked trajectory and
$z_i(u)=\langle\mathrm{mateK},v_i(u)\rangle$. Push the probability

$$
\frac{|z_i(u)|}{|\int z_i\,d\mathrm{city}|}\,d\mathrm{city}(u)
$$

to the physical gauge field via `readLinks`.
[OrbitProbability.lean](OrbitProbability.lean) proves that the integral
of any measurable complex test against this probability equals its
original signed quotient. This uses almost everywhere positivity of
$z_i$. Only the doubled link variables enter the compact space.
[OrbitCompact.lean](OrbitCompact.lean) takes a subsequence in the
countable product of these spaces of probabilities. A countable set of
periods and all retained levels therefore share a subsequence for
**all** continuous gauge tests. The finitely many missing values at a
given level do not affect the limit.

To see the microscopic observable, start with a continuous $f$ on the
doubled links at level $i$. Set $f_i(u)=f(\mathrm{readLinks}(u))$.
[OrbitScalar.lean](OrbitScalar.lean) and
[ForestScalar.lean](ForestScalar.lean) apply the actual gauge kernels,

$$
f_{j+1}(u)=\int T_j(u,s) f_j(s)\,d\mathrm{city}_j(s),
\qquad \|f_{j+1}\|_\infty\le\|f_j\|_\infty .
$$

The pullback at the fine level is independent of the auxiliary labels.
[OrbitGauge.lean](OrbitGauge.lean) and [MeshBare.lean](MeshBare.lean)
identify the two normalized readings exactly,

$$
\left\langle f_k\,1\right\rangle_{\rm sharp}
=\frac{\int f_i z_i\,d\mathrm{city}_i}{\int z_i\,d\mathrm{city}_i}.
$$

[MeshLimit.lean](MeshLimit.lean) proves the uniform bound by $\|f\|_\infty$
and convergence of the left side to the integral of $f$ against the
subsequential probability. The quantifiers allow any sequence of
finite mesh paths with depth tending to infinity. A pulled test depends
on the fitted kernels and the cutoff depth.

## 12. What a general field still needs

[OrbitRetained.lean](OrbitRetained.lean) compares a microscopic mark
descended to $w_i$ with a bounded measurable operator $F$ at level $i$.
The numerator of the error bound is
$D(w_i-\mathrm{acts}(F)v_i)$, divided by $|\int z_i|$.
A compensated lower bound $|e^{-c}\int z_i|\ge e^{-\alpha}$
gives the factor $e^{\alpha-\operatorname{Re}c}$ multiplying this
numerator. A pointwise bound on the projected error by $\varepsilon
|z_i|$ almost everywhere gives an error at most $\varepsilon$, including
when $z_i=0$. These lemmas do not provide either approximation for
renormalized local gluino and curvature products. Their convergence
and the change from the sharp action to the target smooth law remain
open. No Step 14 credit follows from the gauge limit alone.

## 13. Every bounded measurable gauge test on the same subsequence

[KernelDensity.lean](KernelDensity.lean) uses the exact Wilson price
range $[0,2]$. Suppose $|\beta\,\mathrm{penalty}|\le b$. Compare the
two exponential weights on two arbitrary links **before** integrating
the second link in the normalizer. The resulting normalized single-link
factor lies between $\exp(-2b)$ and $\exp(2b)$. The likelihoods are
nonnegative with sum one, so the full transition density on a coarse
lattice with $E$ gauge edges obeys

$$
\exp(-2bE)\le T(u,s)\le\exp(2bE).
$$

[OrbitDominated.lean](OrbitDominated.lean) and
[MeshHaar.lean](MeshHaar.lean) integrate these inequalities against the
positive normalized fine projection. One transition suffices. There
is no product over the earlier block steps.

At each fixed period and retained level suppose that the above bound
on the coupling times the penalty holds eventually, with a constant
that may depend on the period and level. For a bounded measurable $f$
approximate $f$ by a continuous $g$ in $L^1(d\mu+d\lambda)$, where
$\mu$ is the weak limit of Section 11 and $\lambda$ is the gauge Haar
probability. The two approximation errors are bounded by
$\exp(2bE)\int |f-g|d\lambda$ and $\int |f-g|d\mu$.
[OrbitMeasurable.lean](OrbitMeasurable.lean) and
[MeshMeasure.lean](MeshMeasure.lean) prove convergence on the original
subsequence for every bounded measurable test.

[MeshEvents.lean](MeshEvents.lean) identifies the readings with bare
sharp expectations whenever the depth exceeds the observing level.
[MeshCommon.lean](MeshCommon.lean) proves the common limit theorem
including, for **every** measurable set $A$ at the observing scale,

$$
e^{-2bE}\lambda(A)\le\mu(A)\le e^{2bE}\lambda(A),\qquad
\mu(A)=0\ \Longleftrightarrow\ \lambda(A)=0.
$$

The indicator may have a boundary of positive Haar measure. This is
setwise convergence of the retained marginal, with a fixed test as the
cutoff varies. The argument gives no uniformity in the period, in the
observing level or over a changing family of tests.

## 14. Integrable operators on the tagged Fock space

Fix the period and observing level. For the vacuum trajectory $v_i$ write
$w_i=(\int z_i)^{-1}v_i$, including all the auxiliary labels. Suppose
$\|w_i\|\le d_i$ almost everywhere for every sufficiently deep cutoff.
The starting depth and $d_i$ may depend on the period and level.
[OrbitDual.lean](OrbitDual.lean) proves

$$
\left|\int \langle\mathrm{mateK},F(u)w_i(u)\rangle\,d\mathrm{city}_i(u)\right|
\le d_i\int\|F(u)\|\,d\mathrm{city}_i(u).
$$

The left side is the modulus of the original quotient.
[OrbitSeparable.lean](OrbitSeparable.lean) proves separability in this
$L^1$ norm, including the finite sweep labels. By compactness of the
product of weak-star balls, [MeshOperator.lean](MeshOperator.lean)
selects a single further subsequence for **every** such operator at all
the countably indexed periods and levels. Denote the resulting complex
linear functional by $\psi_i$. [MeshAgreement.lean](MeshAgreement.lean)
identifies its restriction to bounded measurable gauge functions,

$$
\psi_i((f\circ\mathrm{readLinks})1)=\int f\,d\mu_i,
\qquad \psi_i(1)=1,\qquad 1\le\|\psi_i\|\le d_i .
$$

Positivity here concerns the scalar gauge restriction. General Fock
insertions can be complex. [OrbitMoving.lean](OrbitMoving.lean)
also permits a cutoff-dependent test $F_n$ tending to $F$ in $L^1$.
The additional finite-cutoff error is at most $d_i\|F_n-F\|_1$.

## 15. The unseparated joint test

[JointSource.lean](JointSource.lean) inserts the exact sum
$\sum_x a^{4r} f((a x_j)_j)\,\mathrm{column}(x,l,Z)$ into the sharp
expectation. No distinctness condition on the sites is used.
Let $W_{n,i}$ be its descent through the actual steps to level $i$ at
cutoff $n$. [MeshResidual.lean](MeshResidual.lean) gives the following
sufficient estimate for a tolerance $\varepsilon$,

$$
D\big(W_{n,i}-\mathrm{acts}(F_n)v_{n,i}\big)
\le \varepsilon\,\big|\int z_{n,i}\big|.
$$

Here $D$ integrates the absolute value of the vacuum projection **after**
summing the ordered insertions. [MeshRecovery.lean](MeshRecovery.lean)
proves convergence of the sharp lattice correlation if for each positive
tolerance one can choose a level and an $L^1$-convergent family of
operators satisfying this estimate eventually on the selected sequence.
The mixing matrix and spacing may change with the cutoff.

The remaining work is to produce these approximations for the physical
renormalized fields, verify the uniform vacuum bound on the chosen fitted
histories, and control the centered difference to the fixed smooth
regulator in [RetunedLimit.lean](Paper/RetunedLimit.lean). The finite
error inequality alone does not establish any of these three assertions.

## 16. Relative convergence on all measurable events

Fix a period and retained level and suppose the eventual penalty bound
of §13 holds. The subsequence from that section works unchanged.
For each $\varepsilon>0$, all sufficiently deep cutoffs obey both bounds

$$
\begin{aligned}
\left|\langle f\rangle_n-\int f\,d\mu_i\right|
 &\le\varepsilon\int |f|\,d\mathrm{Haar},\\
|\mu_{n,i}(A)-\mu_i(A)|&\le\varepsilon\mu_i(A).
\end{aligned}
$$

The first estimate is simultaneous for every bounded measurable complex
$f$, with no common bound on the sup norms. The second is simultaneous
for every measurable $A$. Both $A$ and $f$ can depend on $n$.
Thus the projected probabilities converge in total variation, with
relative control of the probabilities of shrinking events.
The error is zero on null events.

The proof uses the noise in a single native transition. With $s$ the
signed coupling times the penalty, $a$ the reciprocal of the one-link
normalization and $Q$ the predicted coarse links, the possible densities
belong to the continuous image of a compact parameter space,

$$
(s,a,Q)\longmapsto
\left[V\longmapsto\prod_e a\exp(-s\,\mathrm{price}(V_e Q_e^{-1}))\right],
\qquad |s|\le b,\qquad 0\le a\le e^{2b}.
$$

[NoiseCompact.lean](NoiseCompact.lean) proves this independently of
the fine lattice and the prediction rule. [NoiseProbe.lean](NoiseProbe.lean)
pairs each density with $f$. On the Haar $L^1$ unit ball the resulting
functions of the density vanish at zero and are 1-Lipschitz in the
uniform norm. [CompactTests.lean](CompactTests.lean) uses two finite
nets, first on the compact family of densities and then on the resulting
vectors of complex values. [NoiseReading.lean](NoiseReading.lean) proves
that the native sum over choices is a convex combination. Positivity
and normalization at the next finer level preserve the net error.

[MeshTV.lean](MeshTV.lean) therefore upgrades convergence of the
finitely many representative tests to uniform convergence on the ball.
[IntegralOscillation.lean](IntegralOscillation.lean) rescales by radii
strictly above the integral norm to allow zero norm.
[MeshRelative.lean](MeshRelative.lean) applies the lower Haar bound
of §13 to the indicator estimate and proves both conclusions on a single
subsequence for every indexed period and retained level. The threshold
can depend on the period, level and tolerance. The comparison involves
the projected gauge marginal. It supplies no control of the unprojected
Grassmann residual of §15.
