# Proof guide for the construction reductions

Occurrences of `T`, `IsWightman`, `Supersymmetry`, `SpectrumCondition`,
`Interacting`, `IsChargeSequence` and `SuperYangMills` refer to the
[article](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Target.lean).
Space has indices 0, 1, 2 and time has index 3. The inner product is linear
on the right. All continuum statements in this guide are conditional on
the stated sector or moment hypotheses.

## 1. A finite-support test for the charge limit

Fix coefficients `z,y` for the actual current in the target. Pair each upper
spinor component with its adjoint. Write $L=R+1$ and $h_R(t,x)=a(t)b(x/L)$
with $a$ real of integral one and $b$ real, compact and one near zero.
Use a spatial partition of unity by integer translates of one smooth cell,
and multiply the cell by the normalized standard clock to form $u$.
For the standard profile `standard` define

$$
d_α=\operatorname{Re}\langle Ω,
 \{J_α^*(u),J_α(\mathrm{standard}\ 11)\}Ω\rangle,
\qquad d=d_0+d_1.
$$

The precise tests are in [Reference](ChargeLimit/Reference.lean).
Here and below the real adjoint pairing uses the target Majorana matrix.
The two diagonal terms are nonnegative by the finite-volume bulk estimate
in [Positive](ChargeLimit/Positive.lean). The proof takes arbitrarily large
cubes of translated cells. Interior row sums equal the displayed reading,
and boundary rows cost only surface order because distant cells are
orthogonal in the paired real Hilbert space. A negative row sum would
contradict positivity of the norm squared. No sign condition on each
off-diagonal entry of the Gram matrix is used.

Conservation transfers the interior row sum between clocks. The derivative
of a compact time primitive changes the clock, and the remaining spatial
derivatives are supported in a spacelike shell. Transpose the finite patch of
mixed-clock Gram entries to transfer the cell's own clock as well. The bound
11 only occurs with the standard tests. Thresholds for other profiles may
depend on the profile. See [Plateau](ChargeLimit/Plateau.lean),
[ClockTransfer](ChargeLimit/ClockTransfer.lean) and [Trace](ChargeLimit/Trace.lean).

Here is the infrared step of the implication $d=0$ ⇒ charges. Let
$X_R=(J_α(h_R)Ω,J_α^*(h_R)Ω)$. On translating by $p$, $|p|\le1$, split
the cutoff difference into a cellwise constant part and a remainder.
The remainder is a mixed difference, of size $C|p|/L^2$ in the required
test seminorms. The differences between neighboring constants satisfy the
same estimate. The paired Gram matrix $G$ has bounded range. Zero row
sums on active rows permit the replacement

$$
\sum_{ij}c_ic_jG_{ij}=-\tfrac12\sum_{ij}(c_i-c_j)^2G_{ij}.
$$

There are $O(L^3)$ cells and boundedly many neighbors per cell. Thus
$\|(U(p)-1)X_R\|\le C|p|/\sqrt L$. Each channel inherits the bound.
All constants here can depend on the sector, coefficients, clock and
spatial profile. See [Gram](ChargeLimit/Gram.lean),
[Frozen](ChargeLimit/Frozen.lean) and [Infrared](ChargeLimit/Infrared.lean).

For the weak limit, localize both the word and its adjoint at radius
$L^{1/4}$. The dyadic spatial estimate in [Spatial](ChargeLimit/Spatial.lean)
and the last modulus give $O(L^{-1/4})$ for the pairing of the localized
bra with the current on the vacuum. The Schwartz tails beat every
polynomial loss. [Uniform](ChargeLimit/Uniform.lean) and
[Diagonal](ChargeLimit/Diagonal.lean) justify these losses in the presence
of unbounded field products. A norm bound on $J_α(h_R)Ω$ independent of
$R$ is unnecessary. The graded bracket stabilizes on compact words, and
its norm limit on every Schwartz word gives the vector for the charge.
[Vacuum](ChargeLimit/Vacuum.lean) turns this into the literal weak limit
on the polynomial domain. The reverse implication evaluates the weak
limit on the two fixed cell bras and uses vacuum annihilation.

The result [LimitPair](ChargeLimit/Step28.lean) includes both weak limits,
the norm limits of brackets on words, the adjoint identity and vacuum
annihilation. It does not assert strong convergence of the cutoff charges.
The algebraic word-domain condition is used to define the maps on the entire
chosen domain. [CoreDomain](ChargeLimit/Restrict.lean) restricts the original
sector when necessary. Density alone would not identify unbounded maps
on a larger domain.

## 2. The local flux and the target record

[CompactTests](ChargeLimit/CompactTests.lean) specifies the single and nested
brackets with arbitrary compact word spectators. In the nested test the
quantifiers are eventually in the first radius, then eventually in the
second. No uniform radius in the spectators is required. Graded Leibniz,
adjoints, cutoff control and density extend these conditions to the target
domain. Covariance of the charge follows by comparing a tilted time wall
to the original one with a compact primitive, using the actual spin
coefficients [TimeWall](ChargeLimit/TimeWall.lean),
[CurrentCovariance](ChargeLimit/CurrentCovariance.lean) and
[Covariance](ChargeLimit/Covariance.lean).

With Wightman data and conservation, there is a unique current energy
$e=d/4\ge0$. For every compact test $f$ and allowed profile the vacuum
anticommutator of the cutoff charge with the adjoint current component is
eventually $2e\,σ^μ_{αβ}\overline{\int f}$.
[Flux](ChargeLimit/Flux.lean) proves proportionality to the integral by
translation and convolution. [VacuumTensor](ChargeLimit/VacuumTensor.lean)
fixes the tensor by spin covariance. One fixed temporal entry suffices.
Identifying this $e$ with a derivative of a finite-volume partition ratio
requires a physical argument in matching conventions.

[PhysicalClosure](ChargeLimit/PhysicalClosure.lean) proves mutual adjointness
of the closures and essential self-adjointness of the real combination for
every complex two-spinor, hence in particular for the four real coordinate
directions. The argument uses time-translation smoothing and the energy
identity. See also [ClosedSpin](ChargeLimit/ClosedSpin.lean) and
[LocalActions](ChargeLimit/LocalActions.lean) for the graph and local actions.

## 3. Replacing a field theory by numbers

For a scalar function $m$ on words, `entry m u v` expands the adjoint of
the left word by the target dagger and evaluates the resulting words against
$m$. Positivity means positivity on every finite linear combination, with
Hermitian symmetry. [FieldNumbers](ChargeLimit/FieldNumbers.lean) imposes
normalization, linearity, separate continuity, graded locality and the
strength relation. Add the target Poincaré transformation on the Gram
entries and [EnergyNumbers](ChargeLimit/EnergyNumbers.lean), the
nonnegativity of every Pauli contraction of the translation velocities.
These are `SpectralMoments`. The extra `Ergodic` condition says centered
word vectors can be approximated in Gram norm by sums of translation
differences. Together they form `MomentAxioms`.

The Hilbert realization quotients the null vectors and completes the
result. Adjoint identities give descent of the fields. Continuity and
differentiation of word orbits give the common domain of the generators.
The numerical energy inequalities are equivalent to the Fourier support
condition by [ConeIff](ChargeLimit/ConeIff.lean). For the analytic part,
the kernel theorem gives a joint tempered distribution. Translation of a
suffix gives support in the forward cone for each suffix sum of frequencies.
Total frequency is zero. Compact localization followed by radial approximation
gives joint support. A smooth cutoff of the exponential, equal to it on a
neighborhood of this cone, gives a Schwartz test for every point of the
tube. The decay estimates are locally uniform there. Differentiation and
passage to the boundary prove [spectral_continuation](ChargeLimit/SpectralContinuation.lean).
No tube function or boundary identity is supplied to
[wightman_moments_iff](ChargeLimit/MomentAxioms.lean).

In the opposite direction the ordered data determine the tube and boundary
numbers under `Regular`. Small supported probes give the values in the
Euclidean chamber. Uniqueness continues them through two charts. The
boundary converse uses a one-variable gluing argument and products of
tests. See [FullRead](ChargeLimit/FullRead.lean),
[BoundaryUnique](ChargeLimit/BoundaryUnique.lean) and
[UnitaryCharges](ChargeLimit/UnitaryCharges.lean). The intertwining result
identifies the action on word vectors with matched currents. It does not
identify arbitrary choices of extensions of operator domains.

## 4. From one table to a finite sector law

The [bounded-law theorem](LAWS.md) gives a second proof of existence
without the rank hypothesis. The finite argument below additionally counts
the atoms and gives the sharp rank.

[RankAtMost](ChargeLimit/VacuumRank.lean) bounds the number of generators
for compact word vectors modulo translation differences, using Gram norm
approximation. In the Hilbert realization this bounds the dimension of
the translation-fixed space. The crucial domain issue is that projecting
onto this space need not preserve the original field domain.

Approximate a projected compact vector by convex averages of arbitrarily
distant translates. Locality applied to the even product $A^*A$ bounds
the images under a local polynomial $A$ using vacuum norms of $A^*A$
and $B^*B$. This allows weak actions on projected vectors and then on
their finite-dimensional span. The compressed matrices supercommute
by paired distant averages. An odd compression anticommutes with its
adjoint, so it is zero. The even family has a joint orthonormal eigenbasis.
See [DistantBound](ChargeLimit/DistantBound.lean),
[FixedAction](ChargeLimit/FixedAction.lean) and
[EvenMatrices](ChargeLimit/EvenMatrices.lean).

Lorentz transformations fix this space pointwise. Conjugation contracts
a shear to the identity, and the finite-dimensional sphere is compact.
The shears generate the spin group. The closed cyclic blocks of the joint
basis vectors are mutually orthogonal and covariant. Compact approximation
extends the block Gram identities to Schwartz words. Divide the projection
onto each block by its nonzero vacuum coefficient. The resulting normalized
moments have positive energy and one invariant vacuum. The squared moduli
of the coefficients are their probabilities. [FiniteSplit](ChargeLimit/FiniteSplit.lean)
and [SplitTable](ChargeLimit/SplitTable.lean) prove both directions.
[AggregateLimit.atomic](ChargeLimit/AggregateLimit.lean) gives distinct
ordered tables with positive mass and exactly the least rank bound.
[FiniteLaw](ChargeLimit/FiniteLaw.lean) compares laws at the level of
observable tables. It does not label indistinguishable copies of a sector.

## 5. Two uses of positivity on the mean

The short Ward equations use the Gram rows of five fixed samples of
each operator polynomial. Its degree in inserted fields is at most three,
so the Gram rows need words of length at most six. The vacuum cost uses
length two. The bound of six on the number of simultaneous equations is
a separate polynomial rank argument [AverageEquation](ChargeLimit/AverageEquation.lean).
The determining subset can depend on the table. Vanishing mean squares
pass to almost every sector. Countable tests supply a common full measure set.
A minimizing sequence of coefficients may diverge. The leading homogeneous
equations and the vacuum cost then imply that the escape direction leaves
the measurements unchanged. Removing invisible directions proves attainment
[MeanAttain](ChargeLimit/MeanAttain.lean). The connected bilinear and mixed
bracket force the nonzero normalization [Rigidity](ChargeLimit/Rigidity.lean).
No compact coefficient range or measurable choice of sector-dependent fits is needed.

For the short-distance test put $g$ strictly before time zero, reflect and
conjugate to obtain $f$, and use $g_r(x)=g(x/r)$. The pair is multiplied by
$r^{-2}\log^2 r$, and its reflected double by the square of that factor.
[CutoffMoment](ChargeLimit/CutoffMoment.lean) establishes the ordered
Euclidean reading with frequency cutoffs. Translating the full word in
imaginary time uses a multiplier identity for total frequency, stronger
than support alone. The reflected square dominates the squared modulus
of the pair in each reconstructed sector. The pair itself is the ordinary
diagonal boundary moment of one dilated Schwartz test with the same integral
[EuclideanScaling](ChargeLimit/EuclideanScaling.lean). Consequently the mean
pair limit $c$ and the iterated upper bound $|c|^2$ imply concentration in
mean square. A single subsequence gives the same nonzero logarithmic sample
almost everywhere [EuclideanEstimates](ChargeLimit/EuclideanEstimates.lean).
No uniformity of the short-distance expansion in the separation is used.

The disconnected subtraction is order $r^8$. A pure-power limit nonzero
on any pair must be visible in the fixed nonzero-integral profile, by
positivity, translation, dilation and density [PowerProbe](ChargeLimit/PowerProbe.lean).
This rules out all real pure powers. Finally, under SUSY the nonzero
connected two-point function forces a non-Wick odd four-point witness
[WickTarget](ChargeLimit/WickTarget.lean). The witness follows from a
positive activated current and the energy identity, so a second
independent odd-field short-distance comparison is unnecessary here.

## 6. Explicit free reference and finite lattice comparison

The [free reference](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/be3088e770458fa40ab17d97342285eb4f14c978/paper/notes/free-Gaussian-reference.tex)
uses $C_o=\operatorname{diag}(-ε,ε)$, the negative of the article's
`chargeConj`. [FreeKernel](ChargeLimit/FreeKernel.lean) computes the lower-to-upper
block of $-γ\cdot x C_o^{-1}/(π^2|x|^4)$ using the actual matrices and
proves the diagonal blocks vanish. The internal ordering of the conjugate
bilinears is opposite. For a single pair use the alternating order of
the two negative/positive pairs. Passing to two negatives followed by
the reversed two positives is an even permutation. For four fields keep
the same convention separately on the two pairs.

[FreePfaffian](ChargeLimit/FreePfaffian.lean) evaluates the article's
permutation sum divided by its value on the standard pairing. Congruence
by $I\oplus M$ gives $\det M$ for the cross matrix $M$, including singular
matrices. Summing the diagonal color contraction gives
$3/(π^4|x-y|^6)$. These are separated kernels. Values assigned by total
division on a diagonal play no role on the test supports.
[FreeSmear](ChargeLimit/FreeSmear.lean) proves strict positivity of the
pair integral for every real nonnegative nonzero compact negative-time
probe. An [explicit such probe](ChargeLimit/FreeBump.lean) has integral
one and support within distance $1/16$ of $-e_3/4$.

For the translated reflected double, [FreePlacement](ChargeLimit/FreePlacement.lean)
identifies the original ordered profiles after a change of variables.
In inverse separation $s=1/T$ each cross block contains a factor $s^3$.
The remaining denominators are separated from zero on a neighborhood of
zero times the full compact support. At $s=0$ the determinant factors.
[FreeCluster](ChargeLimit/FreeCluster.lean) proves convergence of the
integrals by continuity. [FreeHomogeneity](ChargeLimit/FreeHomogeneity.lean)
checks the joint powers $r^2$ and $r^4$, including the volume elements.

For [LatticeComparison](ChargeLimit/LatticeComparison.lean) the measurement
at cutoff index $n$ is the literal signed `latticeCorrelation`. First fix
a sufficiently large integer $j$, then the observation scale $q$ sufficiently
large, then the cutoff index $n$ sufficiently large for those choices.
Normalize a single physical bilinear with multiplier $z_q$. The estimates
are a two-sided pair approximation to the free mean and a one-sided bound
on the real reflected double at displacement $j r_q$. In this paragraph
$z_q$ is a mass normalization, unrelated to the current coefficient $z$.

[Matched](ChargeLimit/FreeRunning.lean) requires a reference coupling
$β_q/\log(1/r_q)\to 3/π^2$ and $r_q z_q/β_q\to K>0$. It gives the
coefficient $A=((3/π^2)K)^{-1}$ for the one-letter logarithmic test.
This formulation makes no assertion that a specific microscopic product
of response factors equals this $K$. That identification, mixing with the
reference labels and the lattice comparisons must be proved on the same
trajectory. [Free.construct](ChargeLimit/LatticeShort.lean) combines them
with the finite-rank limit and common Ward fit. [Free.construct_mean](ChargeLimit/LatticeShort.lean)
uses an arbitrary Wightman law and zero mean defect instead.

## Signed compactness and countably many observations

At each order $k$, [ChamberCover](ChargeLimit/ChamberCover.lean)
exhausts the strict time chamber by compact sets $K_{kn}$. Each ordered
test belongs to the closed Schwartz subspace supported in some $K_{kn}$.
The compact set stays fixed during the approximation of that test. There
is a [dense sequence](ChargeLimit/ChamberDense.lean) $f_i$ in each such
subspace. These choices are independent of the cutoff, sector measure,
coefficients and labels. They are classical existence statements.

For a fixed order, label tuple and compact set let $F_m$ be the [finite
signed lattice sum](ChargeLimit/LatticeLinear.lean) at index $m$. For
a finite list $J$ of Schwartz seminorm indices put
$B(f)=M\sum_{j\in J} p_j(f)$, with $M$ a natural number. Then

* pointwise boundedness of the $F_m$ on all ordered tests is equivalent
  to the existence on each such subspace of a $B$ bounding $|F_m(f_i)|$
  for **all** $i,m$,
* Cauchy convergence on all ordered tests is equivalent to these bounds
  and Cauchy convergence at each sample,
* the bounds alone, with the regulator scaling assumptions, give one
  strictly increasing subsequence converging on every ordered test.

The first implication uses [Baire's theorem](ChargeLimit/ChamberBound.lean)
on each closed support subspace. In the reverse direction density extends
the estimate to all tests. Applying it to differences controls approximation
errors uniformly in $m$. [LatticeCompact](ChargeLimit/LatticeCompact.lean)
takes a subsequence in a countable product of closed complex disks. No
positivity of a finite-cutoff correlation or uniqueness of a limit is used.

For sectors, assume almost surely continuous linear dependence on the
test in each fixed support subspace. [Regularity](ChargeLimit/ChamberData.lean)
implies this. For the sector readout $A_s(f)$ use a possibly different
bound $B'$ on the **integral** $\int |A_s(f_i)|\,dP(s)$, also requiring
integrability at each sample. The estimate extends to all tests by
[Fatou's lemma](ChargeLimit/ChamberFatou.lean). Conversely, if each test
is integrable then this absolute cost has closed sublevel sets by the
same lemma, so Baire gives a bound of the required form. This proves
[continuity of the mean](ChargeLimit/ChamberMean.lean) without a common
integrable pointwise envelope. The mean agrees with the lattice limit
everywhere as soon as it agrees on the samples.

[CountedSigned](ChargeLimit/CountedSigned.lean) and
[sampled_criterion](ChargeLimit/CountedMoments.lean) give both directions
for the original signed limits and the target. The moment axioms still
quantify over arbitrary words. No passage to a subsequence is needed for
either equivalence. In the separate [subsequence result](ChargeLimit/FreeSubsequence.lean)
the order of the three limiting parameters in the finite Wick comparisons
is preserved under every cofinal change of cutoff index.

## Exact symmetry before any limit

[CutoffPartition](ChargeLimit/CutoffPartition.lean) uses the positivity
of the ratio to the nonzero reference orientation from `Paper.step03`.
It gives nonvanishing at **every** cutoff for any `IsCutoff`, and the
value $f(0)$ for every order-zero reading. The independent implication
from a normalized continuum limit to eventual nonvanishing remains
in [EmptyWord](ChargeLimit/EmptyWord.lean).

For any volume, the total number of fermion components is even. Sending
every generator to its negative preserves the top form and the Gaussian.
[CutoffOdd](ChargeLimit/CutoffOdd.lean) proves zero on words of odd
fermionic parity when the mixing preserves parity. This argument also
applies at coincident sites.

For the axial symmetry, the site variables of the article are
$σ=λ+ξ$, with auxiliary Gaussian matrix $-C$ in the first copy.
[AuxiliaryParts](ChargeLimit/AuxiliaryParts.lean) uses the right derivative
in `Paper.gaussian_parts`. The single $ξ$ contribution vanishes, and
the contraction of $ξ_p ξ_q$ is $C_{qp}$. In these formulas an arbitrary
physical word may occur on the right, while the prefix has zero auxiliary
derivatives at the site being integrated. [SiteSubtraction](ChargeLimit/SiteSubtraction.lean)
sums the same-site contact against the spin and color coefficients and
uses the exact value $-6$. [DisjointWords](ChargeLimit/DisjointWords.lean)
removes sites from the right, keeping the order intact. The entire
calculation is linear in each mixing row. It works with singular physical
kernels, and the condition of distinct sites follows from nonzero test
weight in a strict chamber.

Write $R$ for the uncorrected mixed word in $σ$, $W$ for the literal
mixed word of the target, $κ$ for the nonzero auxiliary partition
constant, and $ι$ for fermionic parity. [GaussianWords](ChargeLimit/GaussianWords.lean)
proves the two identities

$$
\operatorname{rawAverage}(R)=κ\,ι(W),\qquad
\operatorname{fiber}(R)=κ\,\operatorname{berezin}(e^{λ^tCDλ/2}W).
$$

The flip in the first equality comes from defining the partial integral
by testing with a **left** multiplier. [TwistedTrace](ChargeLimit/TwistedTrace.lean)
moves it to the right. The second equality follows directly by shear
and needs no exchange of insertions. Setting the Gaussian matrix to zero
in the more general word formula and testing against every right factor
proves the first equality in the Grassmann algebra itself.

On regular fields of index $4j$, rotation of $σ$ by a quarter turn has
Jacobian phase $e^{2πij}=1$. The bilinears transform by $-1$, and the
strength letters by $i$ or $-i$ according to spin. Thus on ordered tests
the correlation is unchanged by $Z\mapsto Z\operatorname{diag}(χ)$,
where $χ$ is the list of these phases. This statement in
[AxialCutoff](ChargeLimit/AxialCutoff.lean) has **no** hypothesis on $Z$.
When the selected rows only mix columns of their own phase, a product
of phases different from 1 forces vanishing. For an odd number of pure
bilinear letters, parity preservation already suffices.

[AxialWindow](ChargeLimit/AxialWindow.lean) constructs a smooth trace cutoff
inside the smaller of the target radius and the mod-four radius. It works
for all $N=M\,2B$ with a common $B$, for every real bare coupling.
[AxialPeriod](ChargeLimit/AxialPeriod.lean) achieves prescribed physical
lengths $t_n$ up to $0<N_n a_n-t_n\le 2B a_n$. It leaves $a,β,Z$ unchanged.
This is a geometric construction and supplies no comparison of the two
physical laws. [AxialLimit](ChargeLimit/AxialLimit.lean) passes the zeros
to the aggregate moments by uniqueness on the tube, and to the mean over
arbitrary sectors by the signed limits. Individual vacua can break the
symmetry.

## A single conjugate pair at two scales

Here "odd" counts **bilinears** in pure bilinear products. Every such
product has even fermionic parity. In particular this test is distinct
from the fermionic selection rule.

[GeneratorFrame](ChargeLimit/GeneratorFrame.lean) uses the word Gram form
of the aggregate. A finite list generates if every compact word is a
linear combination of the list modulo the closed span of translation
differences. [FrameCluster](ChargeLimit/FrameCluster.lean) proves that a
word has the same value in all sectors precisely when its averaged
large-translation correlator factorizes against each generator. One
direction uses uniqueness of each sector vacuum. For the converse,
the generators separate arbitrary weights on the sector list.

Suppose the unit and finitely many compact odd words generate. Then all
even bilinear products agree across the sectors. Indeed, concatenating
an odd generator and a translated even word gives zero in the aggregate
at *every* translation. Taking the large-translation limit of an even
concatenation made of two odd words now shows that the products of their
sector readings are also common. Either all odd readings vanish or one
nonzero reading fixes all the others up to a common sign. Using generation
again excludes multiple distinct sectors with the same sign. The aggregate
zeros force equal weights in the second case
[AxialDichotomy](ChargeLimit/AxialDichotomy.lean).
[AxialRank](ChargeLimit/AxialRank.lean) proves the converse criterion.
Under the scalar spectral and zero hypotheses this generation condition
is equivalent to rank at most one, or rank at most two with a nonzero
odd vacuum projection. It is **not** a derivation of a rank bound from
the finite symmetry alone.

For a profile $g$ supported strictly before time zero, move $g$ further
into the past by $j+2$ and take its conjugate reflection for the other
entry. Write $R_j$ for the resulting ordered pair. For any Wightman law
with the signed limits, [RemoteMean](ChargeLimit/RemoteMean.lean) proves

$$
\lim_{j\to\infty}\operatorname{Re} R_j
  = \int |m_s([(\mathsf{bilinear}\;\mathsf{true},g)])|^2\,dP(s).
$$

The proof replaces the Euclidean displacement of a vector by a
Schwartz average of real translations. [RemoteProfile](ChargeLimit/RemoteProfile.lean)
matches the damping multiplier on a neighborhood of the closed forward
cone, including its apex. The averaging kernel has integral one.
[RemoteCluster](ChargeLimit/RemoteCluster.lean) uses the invariant
projection in each sector and the one-point translation identity.
[RemoteBound](ChargeLimit/RemoteBound.lean) dominates the sector integrand
uniformly by a fixed constant times the modulus of its original pair,
integrable by the signed-limit hypothesis. This applies to non-atomic
laws as well. The identity detects a nonzero one-point reading on a set
of positive probability even when its signed mean is zero.

[TwoScales](ChargeLimit/TwoScales.lean) retains the all-order limits,
regularity, spectral tests, protected regulators, rank at most two and
common Ward fit. The additional observations are on the **finite signed
tables**, with a single $g$ of nonzero integral.

* Unless rank at most one has already been proved, require a fixed
  $\delta>0$ with $\operatorname{Re} R_{j,n}\ge\delta$ for arbitrarily
  large $j$, and at each such $j$ for arbitrarily large cutoffs $n$.
  [LongPair](ChargeLimit/LongPair.lean) then gives the required nonzero
  projection and selects the broken case.
* For some $0<A\le C$ and $r_q\to0^+$, require the modulus of the pair
  scaled as in section 5 to lie in $[A,C]$ for arbitrarily large $q$,
  again at arbitrarily large cutoffs for each such $q$.
  [PairCriterion](ChargeLimit/PairCriterion.lean) identifies this with
  a nonzero subsequential limit on the aggregate. The even pair is common
  to all sectors and the disconnected term is negligible there. Thus the
  running test follows without estimating a reflected double.
  [AxialComparison](ChargeLimit/AxialComparison.lean) gives a sufficient
  two-point comparison with the explicit free reference of section 6.

Neither observation permits a single cutoff tied to each scale. Removing
the four-point estimate here uses information about vacuum generation.
It does not reduce the number of orders in the convergence or positivity
hypotheses.

## Deriving the rank bound from density

[AxialSpan](ChargeLimit/AxialSpan.lean) permits the list of odd words
and the coefficients to depend on both the word being approximated and
the requested error. In terms of the aggregate Gram form the test is

$$
\forall w\ {\rm compact},\ \forall\epsilon>0,\quad
\exists u\in\operatorname{span}\{[1],[v]\ (v\ {\rm compact,\ odd})\},
\quad \exists d\in\mathcal D_c,\quad
\|[w]-u-d\|_m^2<\epsilon ,
$$

where $\mathcal D_c$ consists of compact sums in the span of translation
differences. There is no dimension bound in this test. Under the field,
invariance and axial zero conditions,
[AxialDensity](ChargeLimit/AxialDensity.lean) proves that the unit and
**one** compact odd word already suffice, with the empty word allowed as
a second generator in the unbroken case. No energy inequality or
decomposition is used in the proof.

Here are the steps that prevent a circular appeal to finite rank. Write
$P$ for the translation-invariant projection.

1. [ProjectionCost](ChargeLimit/ProjectionCost.lean) identifies the scalar
   infimum of the squared distances to $\mathcal D_c$ with $\|P x\|^2$
   for every compact sum. The upper estimate follows from the closed
   convex hull of translates. Contractivity gives the lower estimate.
   Thus the scalar test gives density in the full invariant space.
2. For $y=P C\Omega$ with $C$ compact, the simultaneous graph bounds
   from section 4 still apply. Write $A y$ for its weak image under a
   compact polynomial, characterized by
   $\langle A y,p\rangle=\langle y,A^\dagger p\rangle$ for domain vectors
   $p$. [PartialImages](ChargeLimit/PartialImages.lean) proves, for even
   fermionic grades,

   $$
   \langle P A^\dagger x,P B y\rangle
      = \langle P B^\dagger x,P A y\rangle .
   $$

   Only the individual weak images are needed, with simultaneous
   approximants on the right. Displace $B$ until locality applies and
   take a common convex average for the two matrix coefficients. No
   bounded action on the full fixed space is assumed.
3. Projected odd and even products are orthogonal by the selection rule
   applied before averaging. For $y$ the projection of an odd product
   and $B$ odd, $P B y$ pairs to zero with every projected odd word.
   Move $B^\dagger$ onto a translated test word to see this, then
   project. Hence density gives
   $P B y=\langle P B^\dagger\Omega,y\rangle\Omega$
   [AxialLine](ChargeLimit/AxialLine.lean).
4. If some $y=P A^\dagger\Omega$ is a nonzero compact odd projection,
   apply step 2 to $A,B$ and use step 3. For every such $B$ this yields

   $$
   \|y\|^2 P B\Omega
     = \langle P B^\dagger\Omega,y\rangle P A\Omega .
   $$

   Compact projected test vectors separate both sides.
   [OddParallel](ChargeLimit/OddParallel.lean) and
   [OddGenerator](ChargeLimit/OddGenerator.lean) reduce all odd
   projections to a single line and return the generators in the
   original scalar quotient.

[OnePair](ChargeLimit/OnePair.lean) therefore needs only the small-scale
observation in the previous section when the density test holds. The
test remains a substantive hypothesis on **all** compact words, including
those containing strength fields. It does not follow just from the
symmetry of the cutoff.
