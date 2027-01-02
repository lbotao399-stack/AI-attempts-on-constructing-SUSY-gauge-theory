# The original SU(2) overlap regulator and its fixed-spacing limits

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
`overlap-adjoint-20261205` · [input 7b56eecdf](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7b56eecdfacc9c327b71d1d26bb0ee3ee80b19ae).
Li Botao, operator. OpenAI Codex GPT-6, proof and verification work, 1–2 January 2027 UTC.
Research branch. Independent physical-scope review remains pending.

## What the kernel checks

Read the [finite statement](Su2Construction/Statement.lean), its [proof](Su2Construction/Finite.lean),
the [Haar statement](Su2Construction/HaarStatement.lean), the [locality statement](Su2Construction/LocalStatement.lean),
the [probe laws](Su2Construction/ProbeStatement.lean), the [physical axial law](Su2Construction/AxialStatement.lean),
the [test norm](Su2Construction/TestStatement.lean), the [time reflection](Su2Construction/TimeStatement.lean),
the [contact product](Su2Construction/ChartStatement.lean), the [smearing laws](Su2Construction/SmearStatement.lean),
the [temporal statement](Su2Construction/TemporalStatement.lean), the [common boxes](Su2Construction/BoxStatement.lean),
the [dressed algebra](Su2Construction/DressStatement.lean), the [uniform bounds](Su2Construction/RadiusStatement.lean),
the [joint expansion](Su2Construction/SpatialStatement.lean), the [fixed-period laws](Su2Thermal/Statement.lean),
the [rectangular theorem](Su2Construction/ThermalStatement.lean), the [limiting laws](Su2Spatial/Statement.lean),
the [iterated limit](Su2Construction/ThermodynamicStatement.lean), the [mass endpoint](Su2Mass/Statement.lean),
the [exact block](Su2Block/Statement.lean),
the [repeated block](Su2Iteration/Statement.lean),
the [joint density norm](Su2Joint/Statement.lean),
the [physical first lift](Su2Fine/Statement.lean),
the [marked locality laws](Su2Weighted/Statement.lean),
the [finite Pfaffian normalization](Su2Scalar/Statement.lean),
the [rooted logarithm](Su2Network/Statement.lean),
the [fine integral with sources](Su2Schur/Statement.lean),
the [conditional fourth coefficient](Su2Quartic/Statement.lean),
the [gauge charts and estimates](Su2Exchange/Statement.lean),
the [combined statement](Su2Construction/ExchangeStatement.lean), its [joint proof](Su2Construction/Exchange.lean)
and the [clause mapping](scope.tsv) together. The conclusion
`XuGap.Su2Construction.exchange_construction : ExchangeConstruction` takes no inputs.
Its original finite part applies at **every** fixed even equal-sided lattice,
spacing $a>0$, $\beta\geq 0$ and real $m\geq 0$. Its massless and residual
specializations have exactly the same definitions of the links, slots and sources.
The source of the convention is [§1 of the spin prescription](../overlap_spin_regulator_dec25.md).

* A01 fixes the model and the order of limits. Every spin circuit has sign $-1$.
  A gauge circuit returns to its starting site. This is the ordinary trace boundary
  condition on any chosen time axis. At a fixed physical side the increasing mesh
  sends the spacing to zero. For $m=a\rho$, $\rho\to0^+$ implies $m\to0^+$.
  All sides then grow together. No transfer matrix or interacting limit is inferred.
* A02 transports the compact product Haar law, the whole weight, the ordered
  sources, scalar spectators and measurable flags by the same site rotation.
  The clover proof follows all four paths before taking a spin component.
* A03 fixes the Pfaffian at $m=1$ to one in the same ordered basis everywhere.
  The real continuation is nonnegative at zero, positive at positive mass.
* A04 proves the minimum insertion degree and the kernel separation criterion.
  A nonzero saturated entry is detectable by integrating against its conjugate
  weighted coefficient. This uses the full support of product Haar. The scalar test
  can depend on the gauge configuration. It gives no lower bound for an arbitrary
  prescribed spectator. The equation recurrence allows every position, including
  repeats and coincident contacts, with the exact $a^4$ coefficient.
* A05 uses the direct finite-matrix alternative specified in the ledger's
  adjoint-overlap closure note. The native fine determinant has no role here.
  Both integrals are displayed with the full finite polynomial and the same
  convolved cutoff. A06 identifies the true spectral sign on the support and
  passes its polynomial approximations through every fixed finite source integral.
* A07 proves a finite strictly positive partition for every allowed mass and
  a positive minimum on each compact mass interval at a fixed lattice.
  No source divides by a background Pfaffian. At zero mass the proof uses
  invertibility at the identity links and positivity on an open neighborhood.
* A08 differentiates the Haar integrand at all three generators of every link.
  The [Leibniz formula](Su2Construction/Polynomial.lean) includes each moving
  row and each ordered matrix pair. The [gauge term](Su2Construction/Density.lean)
  differentiates the full [inner convolution](Su2Construction/Convolution.lean).
  Every zero of the gauge density kills the weighted first derivative. A zero of the
  Pfaffian does not justify that deletion. Regularity of the rows and scalar test
  is only used on the closed support. Smooth functions of fundamental matrix
  entries and the [microscopic rows](Su2Construction/SmoothRows.lean) qualify.
  This extends the link-flow and spectral calculations of the [original link
  proof](../../mass_gap_u12_link_differentiation_20261229/) to arbitrary moving
  ordered coefficients expressed in the same polynomial as A04.

* B01 uses [signed hop paths](Su2Construction/Range.lean) on the periodic
  lattice. At order $L$ the overlap approximant only reads stored links
  within $1+2L$ hops. Its operator error is at most $256(1023/1024)^L$,
  uniformly on the entire admitted domain. Two link configurations agreeing
  in that ball give entry differences at most $512(1023/1024)^L$.
  The Majorana bounds carry the additional factor $|1-m|$.
  The [free spectrum](Su2Construction/FreeSpectrum.lean) and the
  [energy inequality](Su2Construction/Energy.lean) bound the sum of the four
  squared lattice differences of any vector by 28 times the squared norm
  of its image under the free half-overlap. This excludes extra free soft
  species. No interacting infrared bound is used.

### External center probes and axial law

[One coordinate contraction at a time](Su2Construction/SeamCollapse.lean) puts
each closed binary plaquette field on the double seams. Two fields are related by
a link coboundary exactly when their six periods agree. [All 64 assignments
occur as cochains](Su2Construction/BinaryClasses.lean). This statement alone
does not give a positive gauge weight in each class. Both [link
signs](Su2Construction/CenterAction.lean) and [site changes](Su2Construction/CenterGauge.lean)
act on the original Haar integral with all spectator dependence. At zero
background this is the same numerator. No twisted integral is divided by its vacuum.

The corrected face on the closed support obeys the same fundamental
$1/120$ bound. The [spectral proof](Su2Construction/CenterSupport.lean)
and [mode detection](Su2Construction/CenterModes.lean) use the original
adjoint matrix even when the uncorrected plaquette is near minus the identity.
[The Ward identity](Su2Construction/AxialWard.lean) differentiates every
ordered factor. The massive insertion is $2m C(1-D)\,\mathrm{chir}(1-D)$.
The determinant of the quarter rotation is $i$ raised to the actual nullity.
[One fourth-order transformation](Su2Construction/MassQuarter.lean) reverses
the mass at every degree and every real mass. Its weighted coefficients
remain continuous for continuous data even when the matrix choice jumps.

[Physical four-divisibility](Su2Construction/ExactFlux.lean) uses
[the lattice subdivision theorem](../../overlap_lattice_links_20270101/README.md)
and [the four-copy construction](../../overlap_index_four_copies_20270101/README.md).
It holds on the closed support of every zero-flux background. Both the signed
index and the nullity are divisible by four there. The original partition is
even and strictly positive for every real mass. The selected physical measure
continues to use the original nonnegative mass prescription.

[What remains of the sign question](Su2Construction/FluxReduction.lean)
is an equivalence with the assertion for every supported field on each
nonzero double-seam representative. The proof has no such assumption.
It does not establish this assertion. All 63 nonzero classes remain to be treated.

### Euclidean source forms and contacts

[The temporal construction](../sources20_temporal_forms.md) is read on the
equal-sided spin prescription above. For a mass floor $0<\mu\leq1$, a
[finite presentation](Su2Construction/TestData.lean) of a polynomial costs the
sum over its words of $C\prod_j(\sqrt{\mu^{-1}}L_j)$, where $C$ bounds the
scalar coefficient and $L_j$ bounds the Euclidean length of row $j$. The
infimum is taken over all presentations on the active gauge domain.
[Separation](Su2Construction/TestSeparation.lean) uses algebraic dual tests
on each fiber. No equivalence constant depending on the number of slots
enters the [bound on normalized total variation](Su2Construction/TestBound.lean)
for $m\geq\mu$. Integrability and the original ordered coefficient formula
also hold at $m=0$. The physical point factor is $1/(a\sqrt a)$ and the
cell factor is $a^4$. Neither estimate is uniform as $\mu$ tends to zero.

Time is the last coordinate. The reflection acts at $t\mapsto1-t$, inverts
the reflected temporal link, conjugates coefficients and reverses the
entire word. The signs of all integer lifts are included. [Integer
smearing](Su2Construction/TimeSmear.lean) groups the shifts modulo twice
the period and converges in the test norm for every absolutely summable
coefficient on the integer tuples. [Evaluation](Su2Construction/SmearRead.lean)
commutes with this sum. [Gauge invariance](Su2Construction/InvariantAlgebra.lean)
is imposed on the whole polynomial.

The inverse chart acts on the complete source. The [recursion](Su2Construction/WickExpansion.lean)
pairs the first row with each possible later row, with the sign from removing
the intervening rows. [The product](Su2Construction/ChartProduct.lean) is
transported through that exact inverse. Both chart directions cost at most
$M_d$ on degree at most $d$, where $M_0=M_1=1$ and
$M_{j+2}=M_{j+1}+(j+1)\mu M_j$. The reflected pairing is the same normalized
integral. On the unit ball its negative part is at most one. The B02
positivity or vanishing estimate and the corresponding part of B03 remain
open. No positive transfer matrix is claimed.

The finite torus transformations adapt the cited parts of
[the lattice moves](../../lattice_moves_20261230/LatticeMove/) and
[the finite symmetry calculation](../../lattice_gap_dag_20261229/LatticeDag/Symmetry.lean)
by Hope7Happiness and Claude Opus 5.6. The adapted files record source
ranges. Only the finite original-measure transformations enter this proof.

### Common lift and quantitative hopping error

[Integer labels](Su2Construction/BoxData.lean) carry the sign of every
winding. A scalar cylinder at radius $R$ agrees whenever the actual links
on the lifted cube agree and each period exceeds $2R$. Vectors and
polynomials are the finite linear combinations and ordered words on
those labels. [The map between boxes](Su2Construction/BoxBridge.lean)
acts on the whole exterior algebra and has a left inverse on the local
words. [Contacts](Su2Construction/BoxContact.lean) retain the same
charge matrix. The reflected adjoint costs one step and a time translation
costs at most the magnitude of its shift. [Both directions of each
hop](Su2Construction/BoxEntries.lean) use the positive link at its
stored origin. The polynomial reads only the cube of radius $R+1+2L$.

At degree at most $d$, [the full overlap dressing](Su2Construction/DressNorm.lean)
is contractive. Replacing it by its $L$-term polynomial has test-norm
error at most $((1+256(1023/1024)^L)^d-1)$ times the original norm.
[The proof](Su2Construction/DressCut.lean) allows presentations of
higher degree and takes the actual infimum. [Gauge covariance](Su2Construction/DressGauge.lean)
holds for both maps. Both changes of chart multiply the error by at most
$M_d$. [One depth](Su2Construction/DressUniform.lean) suffices for all
polynomials with these fixed bounds, including the normalized integral,
the reflected square and the change in its negative part.

This implements the joint expansion off all four cuts allowed in
[the spin prescription, §3](../overlap_spin_regulator_dec25.md).
### Fixed thermal period

[The rectangular regulator](Su2Thermal/Regulator.lean) allows independent
even periods $S,T\ge 2$ on $S^3\times T$. Its order has $12S^3T$ slots.
The rectangular source estimates use positive mass. The [joint proof](Su2Construction/Thermal.lean)
gives the identity of Haar laws, cutoffs, signed hops, Majorana matrices,
Pfaffians, denominators and event-restricted integrals of **every** exterior
polynomial at $S=T$, including the original residual trajectory. These
identities hold at all real masses. They do not require a positive lower
bound on a background Pfaffian.

[The cylinder](Su2Thermal/Cover.lean) now restricts just the three spatial
coordinates. At equal time periods and spatial periods above twice the
radius, coinciding projections force equality of spatial lifts. The time
lifts can still differ by any multiple of $T$. The product of their two
winding signs agrees between boxes, which makes [the map](Su2Thermal/Bridge.lean)
independent of the chosen lift and preserves [every contact](Su2Thermal/Contacts.lean).
[Time translations and reflection](Su2Thermal/Shift.lean) cost no spatial
radius even after an arbitrary finite time word. The same depth $L$ as above
gives radius $R+1+2L$, before and after the reflected chart. The combined
approximation statement uses that very polynomial for the exact comparison,
the test norm and the normalized estimates. It makes no assertion of equality
between expectations in different box measures or disappearance of the
original reflection defect.

Source paths are recorded at each adapted section. The finite spin and
link identities retain the attribution to Hope7Happiness and Claude Opus 5.6
given above. The common objects, including SU(2) and its Haar law, are
[shared directly](Su2Thermal/Base.lean).

The imported source definitions include [the original regulator](../../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean)
and [the finite laws](../../mass_gap_u02_finite_measure_20261228/FiniteMeasure.lean).
The [source manifest](sources.json) fixes every path and SHA-256. The directories
of those inputs retain their historical names. No theorem about a physical mass
gap is an assumption.

### Spatial and zero-temperature limits

Fix $a>0$, $\beta\ge0$, $0<m\le1$. The AP [boundary prescription](../overlap_antiperiodic_transfer_dec25.md)
distinguishes this fixed-spacing question from the continuum construction.
At fixed thermal period every spatial sequence going to infinity admits a
single subsequence for all finite ordered words with bounded Borel local
coefficients. The proof uses the actual integrated Majorana weight.

* [Pressure](Su2Spatial/Pressure.lean) bounds the normalized vacuum density
  by $\exp(CV)$ for $V=S^3T$. For a set of $k$ distinct links the
  [packing](Su2Spatial/Packing.lean) chooses disjoint translates. Independent
  Haar integrals on these translates, together with invariance of the
  interacting reading, give the following [marginal estimate](Su2Spatial/Marginal.lean).
  For any measurable event on these links of product Haar probability
  at most $\exp(-t)$, $t\ge0$, its normalized probability times $t$ is at
  most $(k^2+1)C+1$. The result is uniform in both periods.
* [Countable approximation](Su2Spatial/Approximate.lean) and the
  [first extraction](Su2Spatial/Common.lean) use this uniform absolute
  continuity. They cover discontinuous Borel tests without a separability
  assumption in the supremum norm. Gauge invariance is imposed on the
  entire polynomial. The [exchange sign](Su2Spatial/Grading.lean) for
  degrees $d,k$ is $(-1)^{dk}$ before any integration.
* [Two extractions](Su2Spatial/Extraction.lean) give strictly increasing
  $u,v_t$ with $T=2(u(t)+1)$ and $S=2(v_t(j)+1)$. First take $j$ to
  infinity, then $t$. The [second limit](Su2Spatial/Iterated.lean)
  covers all finite spacetime supports. The normalized functional preserves
  translations, Hermitian reflection, gauge invariance and signed contacts.
  Both limits commute with absolutely summable integer-time smearings.
* The [norm closure](Su2Spatial/Quasilocal.lean) is defined before choosing
  either subsequence. It contains full overlap dressings, their mixed products
  with local words and subsequent reflections and smearings. The proof
  [extends both limits](Su2Spatial/Extension.lean) using the same subsequences.
  The [negative part](Su2Spatial/LimitDefect.lean) converges and every
  eventual lower bound passes to the limit. The bounds depend on the fixed
  mass and cutoff. Neither positivity nor decay of the defect is proved.

These limits give no interchange with the continuum limit along the prescribed
equal-sided boxes. In particular they do not identify any two possible
subsequence limits or a common critical trajectory.

### Removal of the temporary mass

[C08](../density_continuation_mass_endpoint.md) compares two masses at the
same cutoff. Here the choice uses the two finite positive partition integrals
directly. The [signed product formula](Su2Mass/VacuumProduct.lean) and
[monotonicity](Su2Mass/Monotone.lean) give $Z(0)\le Z(m)\le Z(1)$ for
$0\le m\le1$, even on lattices admitting zero modes. With $N$ the period
and $D=12N^4$ the original slot count, the [costs](Su2Mass/Data.lean) are

$$
E=\frac{Z(1)D!}{Z(0)},\qquad B=E(1+E)D,\qquad
m_N=\frac{\min(1,a)}{N^N(1+2^D B)}.
$$

* [Ordered minors](Su2Mass/Minors.lean) and [both denominator terms](Su2Mass/Quotient.lean)
  bound the integral of the absolute difference of two normalized source
  densities by $B|m-t|$ times the existing projective test norm at one.
  At zero mass this uses the original Haar measure even for
  [saturated sources](Su2Mass/Saturated.lean).
* Both $m_N$ and $m_N/a$ lie in $(0,N^{-N}]$. The sum of variations
  over the [entire ordered coefficient array](Su2Mass/Array.lean) is at most
  $N^{-N}$. The gauge event can be chosen separately for each component.
* For any [polynomial family](Su2Mass/Polynomial.lean) of norm at most
  $K N^q$, the error is at most $K/N$ once $N\ge q+1$ and that bound
  holds. [Term counts, Borel spectators and individual rows](Su2Mass/Families.lean)
  each bounded by $K N^q$ with $K\ge1$ give a norm at most
  $(K N^q)^{L+2}$ for degrees at most $L$.

The trajectory changes no physical row or normalizing convention.
This comparison supplies neither convergence from one spacing to another
nor a prescription for the interacting renormalized mass.

### One exact blocking step

[C05](../uv20_exact_blocking.md) starts at period $3N$ and spacing $a$,
ends at period $N$ and spacing $3a$, and preserves the side length.
[The change of Haar coordinates](Su2Block/Haar.lean) solves the last
of each triple of positive links. The inverse is continuous on the
whole product of coarse links and 320 free links per cell. The four
[spin signs](Su2Block/Seam.lean) multiply along the same ordered paths.

[Tree transport](Su2Block/GaugeTree.lean) on the 81 sites per cell gives
the real coisometry $Q$ with the original charge and chirality. The mean
$Q/\sqrt{3}$ has the [physical arithmetic-average factor](Su2Block/Mean.lean).
In the ordered plus convention, precision $sC$ has Pfaffian $s^{6N^4}$
for $s>0$. At $s=3$ the normalized covariance is $-C^{-1}/3$.
[Translation in the mixed exterior algebra](Su2Block/Translation.lean)
and [integration of the centered variables](Su2Block/Noise.lean)
hold with arbitrary odd or even spectators.

The [unnormalized image](Su2Block/Physical.lean) is a bounded Borel
functional on every exterior degree. At each coarse field it integrates
the original action and ordered coefficients over the actual fiber.
Its total returns all the original tests, including arbitrary fine
Borel events and [saturated readings](Su2Block/Detection.lean).
This step supplies no uniform bound on an iteration of physical images.

### Repeated blocking and the axial change

[C06](../uv20_exact_blocking.md) holds at every finite depth $j$.
[The paths](Su2Iteration/Paths.lean) have $3^j$ consecutive links.
[The product of Haar coordinates](Su2Iteration/History.lean) parametrizes
each full fiber. The coefficient at each fine site in the
[hierarchical average](Su2Iteration/Entries.lean) is $9^{-j}$ times its
actual adjoint transport. With $b=3^j$, the physical mean matrix is
$b^{-1/2}Q_b$ and the covariance is $-c_b C^{-1}$ with
$c_b=(1-b^{-1})/2$. For $j>0$ the [ordered Gaussian](Su2Iteration/Accumulate.lean)
has precision $C/c_b$ and prefactor $c_b^{6N^4}$ at final period $N$.

* [Splitting at any depth](Su2Iteration/Split.lean) gives the same link
  map, average and full density. [Two retained rows](Su2Iteration/Mixed.lean)
  have the exact mixed contact with both field orders. [All intermediate
  insertions](Su2Iteration/Marks.lean) are allowed together, including odd
  spectators, before gauge integration. There is no vacuum denominator.
* [The left field equation](Su2Iteration/Left.lean) gives the
  [trace identity](Su2Iteration/Variation.lean) on every polynomial.
  [Skew symmetrization](Su2Iteration/Bilinear.lean) gives the original
  massive insertion with coefficient $m$. The tested [divergence](Su2Iteration/Divergence.lean)
  keeps the fine overlap [remainder](Su2Iteration/Remainder.lean).
* With marks present at every step, the [integrated identities](Su2Iteration/Transported.lean)
  include both the spectator variation and the transformed kernel.
  The original finite inverse determinant remains inside the gauge
  integral. No bare coarse Dirac operator or gain uniform in the
  physical cutoff follows from these equalities.

### Full relative density and its norm

[C10](../uv20_joint_density_norm.md) uses the same block. A [finite decomposition](Su2Joint/Atomic.lean)
uses all degrees of the exterior algebra. Its [cost](Su2Joint/Norm.lean)
is the sum of the absolute coefficients times the products of row
sizes. The infimum separates polynomials. Taking the [supremum](Su2Joint/Uniform.lean)
over all links preserves submultiplicativity. The row size is
$2\|f\|_2+\sum_j\rho_j|c_j|$ with positive tag weights.

* The [centered moment](Su2Joint/Centered.lean) and [expansion](Su2Joint/Contraction.lean)
  give a factorial-free estimate. The [precision-two reference](Su2Joint/Reference.lean)
  is stationary. The [conditional mean and noise](Su2Joint/Conditional.lean)
  cost at most $2/\sqrt3+1/\sqrt2 < 39/20 < 2$ per unit spin row.
  The [bilinear identity](Su2Joint/Transfer.lean) and [Haar conditioning](Su2Joint/Image.lean)
  give the original physical block at every coarse configuration.
* The quadratic exponential is the [finite product](Su2Joint/Factors.lean)
  of one plus each nilpotent row term. Its [left derivative](Su2Joint/Logarithm.lean)
  has the original plus sign. [Descending recursion](Su2Joint/Euler.lean)
  divides by the number of unoccupied slots. This proves [equality of kets](Su2Joint/RelativeKet.lean)
  for all polynomials, even when the original Pfaffian vanishes.
* Each bounded Borel row is paired with an odd tag.
  [Ordered extraction](Su2Joint/SourceOrder.lean) gives the sign
  $(-1)^{k(k-1)/2}$ for $k$ left derivatives. It [commutes with blocking](Su2Joint/TaggedFiber.lean).
  The [full image](Su2Joint/AllSources.lean) retains every coefficient,
  including all contacts. For $j$ steps, $b=3^j$, the [conditional covariance](Su2Joint/Rescale.lean)
  is $-(1-Q_b^\dagger Q_b/b)C^{-1}/2$ and each retained degree $k$
  costs at most $b^{-k/2}$ in mean row lengths.

On a fine lattice of volume $V$, the [fermion cost](Su2Joint/Volume.lean),
[convolved gauge weight](Su2Joint/Collar.lean) and [all tags](Su2Joint/Complete.lean)
give the following bound both initially and after each of the prescribed
steps, for $0\le m\le 1$.

$$
\exp\left[(6\log 2+6\beta-12+24(2-m))V+
  2\sum_j\rho_j\sup_U\|F_j(U)\|_2\right].
$$

At depth $j$, $V=81^j V_c$. This extensive bound on an unnormalized
density gives no uniform estimate on normalized continuum correlations.

### The physical first inverse

[C01](../../openai_november_reproduction_20261201/overlap/C01_FIRST_PHYSICAL_GAP.md)
uses the same $3^4$ cell and the same noise. On the closure of the nonzero gauge density
the [adjoint chord](Su2Fine/Chord.lean) is at most twice the fundamental chord.
The [face bound](Su2Fine/Support.lean) is $1/60$. The [Wilson slack](Su2Fine/Wilson.lean)
is at most $511/512$. If $A$ is the unpolarized Wilson operator, the
[shifted estimate](Su2Fine/Transfer.lean) and [gradient identity](Su2Fine/Gradient.lean)
give

$$
\|A+4I-8D\|\le 3293/1000,\qquad
\|\nabla v\|^2\le (293/500)\|v\|^2+16\|v\|\,\|Dv\|.
$$

The [three-point identity](Su2Fine/Neumann.lean) has a nonnegative second-difference
square as its remainder. [Tensorization](Su2Fine/Cube.lean) keeps the coefficient
$1/9$ on the sum of 81 entries. The four [path errors](Su2Fine/TreeError.lean)
are bounded by $(6,4,2,0)/60$. The [comparison](Su2Fine/Comparison.lean)
retains the signed boundary hops. Consequently the [cell estimate](Su2Fine/Poincare.lean)
and the [lifted quadratic form](Su2Fine/Lift.lean) give, for every $m\ge 0$,

$$
\begin{aligned}
\|v\|^2 &\le \|Qv\|^2+(6/5)\|\nabla v\|^2+(3/32)\|v\|^2,\\
\operatorname{Re}\langle v,(D_m+Q^\dagger Q)v\rangle
&=\|Dv\|^2+m\|(I-D)v\|^2+\|Qv\|^2\ge \|v\|^2/10000.
\end{aligned}
$$

The [triangular translation](Su2Fine/JointAction.lean) identifies this exact
coefficient in the joint action. Each of the two lifted matrices, with and
without left multiplication by $C$, and both adjoints have
[inverse norm at most 10000](Su2Fine/Pointwise.lean). At zero-weight fiber
points the original ket and all its readings vanish. The estimate concerns
the first fluctuation integral. The physical massless operator may have zero modes.

### Marked locality at the first lift

[C02](../../openai_november_reproduction_20261201/overlap/C02_FIRST_LIFT_MARKED_LOCALITY.md)
uses the original hopping graph. For $0\le m\le M$ choose
$R=1/(10^{11}(1+M))$. On each positive link let the real site function
$f$ change by at most $t$, where $0\le t\le R$. The
[weight](Su2Weighted/Conjugate.lean) multiplies the kernel at $x,y$
by $\exp(f(x)-f(y))$. Coarse sites carry the exponent at the physical root.

* The signed [hops](Su2Weighted/Slope.lean) change the Wilson operator
  by at most $16t$. Inside the [complex ball](Su2Weighted/WilsonChart.lean)
  of radius $R$ in the maximum adjoint link norm the slack stays below
  $1023/1024$. The full [binomial series](Su2Weighted/Binomial.lean)
  has a first difference bound $1024^2$ times the slack change.
  [Analyticity](Su2Weighted/Holomorphic.lean) uses the same series.
  Transpose agrees with inverse on orthogonal complex link matrices.
* The [ordered tree](Su2Weighted/Route.lean) has length at most eight.
  In the same ball the [two averages](Su2Weighted/Ball.lean) have weighted
  norm at most 2. The [complete lift](Su2Weighted/Chart.lean) differs from
  the real unweighted lift by at most $1/20000$. Both inverse norms are
  bounded by 20000. Reversing $f$ gives the two real adjoints.
* For sets $X,Y$ at signed-hop separation at least $k$, the
  [operator bound](Su2Weighted/Separate.lean) gains $\exp(-tk)$.
  The [Hilbert–Schmidt bound](Su2Weighted/Hilbert.lean) costs a further
  $\sqrt{12\min(|X|,|Y|)}$. The proof uses the [truncated distance](Su2Weighted/Distance.lean)
  and includes empty sets and all wraparounds.

For a [single-link variation](Su2Weighted/Support.lean), at most two site
rows of the Wilson matrix and one coarse site row of the average change.
The [trace bound](Su2Weighted/Trace.lean) tests against every rectangular
operator. The [power estimate](Su2Weighted/TracePower.lean) carries the
trace-class difference through the complete series. The
[real derivative](Su2Weighted/Flow.lean) follows the actual left link
rotation with the [moving adjoint tangent](Su2Weighted/Rotation.lean).
A derivative at any position outside the [ordered path](Su2Weighted/PathMarks.lean)
annihilates the corresponding average entry.

For $r\ge 1$ ordered rotations with induced generators $T_j$ the
[Cauchy estimate](Su2Weighted/AllOrders.lean) multiplies each uniform
constant by

$$
\left(\frac{2(r+1)}R\right)^r \prod_{j=1}^r\|T_j\|.
$$

For $Q,Q^T,Q^TQ$ the [constants](Su2Weighted/AllPhysical.lean) are
49152, 49152 and 196608. For the full lift and its inverse they are
$16000000(1+M)$ and $6400000000000000(1+M)$, also for the
[charged operators](Su2Weighted/Majorana.lean). The [marked cuts](Su2Weighted/MarkedCut.lean)
gain $\exp(-tk)$ in trace and Hilbert–Schmidt norms without the cardinality
factor. The [ordered trace products](Su2Weighted/Cycles.lean) use a single
trace-class insertion. These estimates leave the summed rooted log-Pfaffian
expansion and its subtraction to C03.

### Ordered Pfaffian and exact finite subtraction

For [C03](../../openai_november_reproduction_20261201/overlap/C03_ROOTED_FINE_LOG_PFAFFIAN.md)
write $B_m=D_m+Q^TQ$ on real links. The [segment](Su2Scalar/Segment.lean)
$(1-s)I+sB_m$ is accretive for $0\le s\le 1$. Multiplying by the original
charge matrix gives a skew form with the same spin reality. Its
[ordered Pfaffian](Su2Scalar/Orientation.lean) starts at one, is real
and never vanishes. Hence $F_m(U)=\operatorname{Pf}(C B_m(U))>0$ on
each admitted component. With $V=(3n)^4$ fine sites the
[determinant bounds](Su2Scalar/Density.lean) give

$$
-6V\log 10000\le \log F_m(U)\le 6V\log(\max(1,m)+1).
$$

The only [subtraction](Su2Scalar/Subtraction.lean) is the value at the
flat configuration with identical mass, average and spin seams.
Writing $L_m(U)=\log F_m(U)-\log F_m(I)$, the scalar with gauge
density $w_\beta$ and arbitrary spectator $p$ is exactly

$$
w_\beta(U)\,3^{-6n^4} F_m(I)\exp(L_m(U))p.
$$

The noise identity holds on the entire coarse exterior algebra. No
regulator was integrated out in defining the subtraction.

For the [relative matrix](Su2Scalar/Ratio.lean)
$X=B_m(U)^{-1}(B_m(U)-B_m(Z))$ the same complex ball as C02 gives
$\|X\|\le 1/2$. The [affine determinant derivative](Su2Scalar/Jacobi.lean)
and [termwise differentiation](Su2Scalar/Power.lean) prove the
[exponential identity](Su2Scalar/Exponential.lean). At real admitted
endpoints the spin involution fixes the inverse and
[every trace](Su2Scalar/TraceReality.lean). Thus

$$
L_m(Z)-L_m(U)=-\frac12\sum_{\substack{k\ge 1\\\mathrm{trace\ powers}}}
\frac{\operatorname{Tr}(X^k)}k .
$$

### Summation over the link derivatives

The [real rotation](Su2Network/Fundamental.lean) on each link is right
multiplication by the exponential of the real linear combination of the
three color basis matrices divided by two. Its determinant is one.
[Conjugating each basis matrix](Su2Network/Conjugation.lean) identifies
its adjoint with the exponential used in the complex chart. This applies
to every link simultaneously, including the reversed paths.

For $0\le m\le M$ the [window](Su2Network/Radius.lean) has rate $s=R/2$
and radius $r=1/(2\,\mathtt{total}(s,M))$, with $R$ from C02.
The [relative perturbation](Su2Network/Variation.lean) has row bound
$r\,\mathtt{relativeCost}(s,M)\le 1/2$ in the full series norm.
For a fixed link and generator, [rooting the trace](Su2Network/Root.lean)
uses half the decay to sum over the initial spin, color and site.
[Summing the wrapped distances](Su2Network/Shell.lean) costs at most

$$
\mathtt{slotCost}(s/2)=12\left(\frac{2}{1-e^{-s/2}}\right)^4.
$$

For an ordered list of link and generator labels,
[extent](Su2Network/Span.lean) is the shortest closed walk visiting
the listed link origins with one unit charged per visited label.
Its minimum is attained and only the set of labels matters.
[The derivative](Su2Network/Permutations.lean) sums the series
coefficients over **all** permutations, including repeats.

Fix one label. In [rootedDegree](Su2Network/Order.lean) the degree-$k$
sum runs over every ordered list containing that label. Each term is
the absolute derivative times $\exp(s\,\mathtt{extent}/2)/k!$.
For $0\le t\le r$ the [tail](Su2Network/Remainder.lean) obeys, for
every starting degree $k$,

$$
\sum_{\substack{j\ge k\\\mathrm{Taylor\ degrees}}}
t^j\,\mathtt{rootedDegree}(j)
\le \mathtt{slotCost}(s/2)\,r\,\mathtt{relativeCost}(s,M)(t/r)^k.
$$

At a [real admitted endpoint](Su2Network/Physical.lean) with all
coordinates bounded by $t$, the convergent sum is exactly the difference
of the two subtracted logarithms. For degrees one through four the
[polynomial](Su2Network/Polynomial.lean) uses these same derivatives.
Its **scalar** error is at most $12V\,r\,\mathtt{relativeCost}(s,M)(t/r)^5$.
Only the scalar error carries the volume. Holomorphy here concerns the
lifted fermion matrix, leaving the smooth gauge cutoff outside the series.

### Fine integration with sources

In the [ordered exterior algebra](Su2Schur/Ordered.lean) let $D$ be the
original Majorana matrix and $J$ the mean of C05. With the same charge
matrix $C$ as before, the [three coefficients](Su2Schur/Completing.lean)
of the fine integral use

$$
A=D+J^{\mathsf T}(3C)J,\qquad
A^{-1},\qquad A^{-1}J^{\mathsf T}(3C),\qquad
3C-(3C)JA^{-1}J^{\mathsf T}(3C).
$$

Only $A$ is inverted. [On the kernel of $D$](Su2Schur/Kernel.lean),
$J$ maps into the kernel of the last matrix. Its two-sided inverse there
is $A^{-1}J^{\mathsf T}(3C)$. The
[ordered integration identity](Su2Schur/Identity.lean) uses the
top-degree reading to fix the scalar, including its sign. The
[coarse polynomial](Su2Schur/Output.lean) is tested against every
retained polynomial on each original Haar fiber. A pair of fine
insertions contributes the ordered product of the two transported
rows minus the contraction through $A^{-1}$. The recursion includes
all higher degrees. It never divides by a coarse vacuum reading.

For each finite family of rows, weight row $i$ by $u_i\ge0$ and each
coarse generator by $h>0$. After extracting the lifted fine Pfaffian
and its Gaussian divisor, the [sum of the norms over all subsets](Su2Schur/Uniform.lean)
of the family is bounded by

$$
\exp\left[
(100+10000\sqrt{3}\,h)
\sum_{\substack{i\\\mathrm{source\ rows}}}u_i\lVert f_i\rVert_2
+6 n^4h^2\,30003\right].
$$

Here $n$ is the coarse side. On the [entire complex chart](Su2Schur/Whole.lean)
of C03 the three constants $100$, $10000\sqrt{3}$ and $30003$
can be replaced by $\sqrt{20000}$, $120000$ and $720003$.
The coarse density costs volume. The bound for the polynomial of
insertions alone omits that term.

For [each of the three kernels in both orders](Su2Schur/Transpose.lean),
the rate $s$ and radius $r$ are those of C03. At degree $k$ take the
sum of absolute values of the actual ordered link derivatives divided
by $k!$. The [open walk](Su2Schur/Route.lean) joins both endpoints
through the link origins with the same unit cost per visited label.
Holding the first endpoint fixed, sum the second one with weight
$\exp(s\,\mathtt{route})$. Alternatively, hold one link-generator
label fixed, sum all lists containing it and sum **both** endpoints
with weight $\exp(s\,\mathtt{route}/2)$. If the first bound summed
over all degrees with weights $r^k$ is the [row bound](Su2Schur/Blocks.lean),
the second costs at most that bound times
$\mathtt{slotCost}(s/2)$. Both estimates are uniform in volume.
Starting at any degree $k$ and using $0\le t\le r$ multiplies the
bound by $(t/r)^k$.

[At a real admitted endpoint](Su2Schur/Together.lean) the product of
the initial vacuum factor, the exponential of the summed logarithm
and the reading of this same polynomial equals the original integral.
The proof controls the first fine integration. Iterated uniform
estimates on interacting normalized densities remain open.

### The fourth Grassmann coefficient on a fixed coarse fiber

Fix the coarse field $V$. The [real density](Su2Quartic/Law.lean) is the
original gauge weight multiplied by $3^{-6n^4}$ and the ordered Pfaffian
of the augmented fine matrix in C04. The [partition](Su2Quartic/Partition.lean)
is its integral over the free Haar links. It is positive precisely when
some reconstruction has nonzero gauge weight. Otherwise the entire
unnormalized polynomial vanishes.

For a positive partition take the normalized expectation with this density.
For four ordered retained slots $i,j,k,r$, the
[raw normalized coefficient](Su2Quartic/Coefficients.lean) is the expectation
of the following expression in the Schur complement, called
$\mathtt{responseMatrix}$ in the code.

$$
\mathtt{responseMatrix}_{ij}\mathtt{responseMatrix}_{kr}
-\mathtt{responseMatrix}_{ik}\mathtt{responseMatrix}_{jr}
+\mathtt{responseMatrix}_{ir}\mathtt{responseMatrix}_{jk}.
$$

The [exact quadratic removal](Su2Quartic/Projection.lean) replaces these
three products by their bilinear covariances. Its inverse restores the
full exterior polynomial. Any of the [six slot coincidences](Su2Quartic/Coincidence.lean)
annihilates all four readings. Integrating the retained variables gives
the [unlifted physical Pfaffian](Su2Quartic/Marginal.lean) with the
original gauge weight at every field, including a singular fine matrix.

For two independent fields $U,W$ with this same lifted law,
[twice each covariance](Su2Quartic/Replica.lean) equals the expectation
of the product of the two entry differences between $U$ and $W$.
Let $s$ be the rate from C03 and $d(i,j)$ the periodic fine distance
between the two retained roots. Here $\mathtt{pairCov}_{ijkr}$ is the
bilinear covariance of the $ij$ and $kr$ entries. The constant
$\mathtt{reducedCost}(s)$ bounds the weighted row of the Schur complement.
The [integrated row estimate](Su2Quartic/PairBound.lean)
at fixed $i,k$ is

$$
\sum_{\substack{j,r\\\mathrm{retained\ slots}}}
|\mathtt{pairCov}_{ijkr}|\,e^{s(d(i,j)+d(k,r))}
\le 2\,\mathtt{reducedCost}(s)^2.
$$

The [two-ended estimate](Su2Quartic/Endpoints.lean) compares any two
admitted endpoints directly. The weighted matrix sign estimate costs
$41536$. Passing to the massive matrix contributes $20768|1-m|$
times the Wilson variation. The [solved link](Su2Quartic/Solved.lean)
costs at most two extra lattice steps. Each entry consequently has a
[continuous extension](Su2Quartic/HybridExtension.lean) to the full
product with at most twice the same weighted variation bound.

C07.2 still requires control between $i$ and $k$ under the interacting
measure. The [rooted estimate](Su2Quartic/Trees.lean) gives the explicit
cost of summing all three pairings once that decay is available.

### The original gauge integral in real coordinates

[Tree and chart laws](Su2Exchange/Statement.lean) · [joint proof](Su2Exchange/Proof.lean)

Fix the ordered coarse products $V$. A based rotation along the ordered tree
sets each tree link to one. [Restoring the tree](Su2Exchange/AllFields.lean)
recovers each original field. The tree Haar variables stay in the integral
for a gauge-dependent insertion. With the tree fixed, the transported mean is
exactly $3^{-1/2}$ times the signed collapse. This holds on the entire fiber.

Take the base field equal to the coarse link at a cell crossing and the
identity on every other edge. On a face crossing both boundaries the base
plaquette is the corresponding coarse plaquette. On every other face it
is one. [Filling the tree](Su2Exchange/Filling.lean) only uses faces of
the latter kind. The distance of each admitted free link to its base, in
the fundamental operator norm, is at most $18/120=3/20$.

The [four real coordinates](Su2Exchange/Guard.lean) use the two complex
entries of the top row. Lebesgue measure with the normalized radial weight
has Haar direction exactly. The extra coordinate is integrated out.
Each face retains the original cutoff on the ordered product of four links.
The guard for intermediate configurations changes no weighted integral. Theorems `chart_borel`, `physical_word_chart` and
`retained_chart` give the integral identity on every fiber for integrable
weighted Borel readings, arbitrary ordered continuous microscopic rows with bounded
Borel spectators, and the entire retained polynomial. They include singular
fields. The [common radius](Su2Exchange/FixedMean.lean) gives an open region
of positive weight uniformly in the volume and the bare coupling.

Write $v(e)$ for the displacement on the free link $e$. Then `stiffness` sums
the squared normal components and twice the squared norms of the ordered
linearized plaquettes. [The lower bound](Su2Exchange/Stiffness.lean)
holds with any nonnegative cell weights. The one-link bound is 162 times
the cell energy and a cell has at most 324 free links. Each incident slot
is counted at its actual multiplicity in [the upper bound](Su2Exchange/Taylor.lean).

$$
\frac{1}{52488}\sum_{\substack{e\\\text{free links off the tree}}}\|v(e)\|^2
\leq \text{stiffness}(V,v)
\leq 2049\sum_{\substack{e\\\text{free links off the tree}}}\|v(e)\|^2 .
$$

In `physical_exponent` the exponent is $-(\beta/4)\,\text{exactEnergy}(V,v)$.
The prefactor retains the exact radial normalization, the guard, the
convolved collars and the field-independent Wilson factor. The affine
energy keeps the base curvature inside the ordered linearized face defect.
If each coarse plaquette is within $\varepsilon$ of one and the maximum
coordinate displacement is at most $r\leq 1/2$, then

$$
\left|\text{exactEnergy}(V,v)-\text{affineEnergy}(V,v)\right|
\leq (2176\varepsilon+17409r)
\sum_{\substack{e\\\text{free links off the tree}}}\|v(e)\|^2 .
$$

For a flat coarse connection the affine energy equals `stiffness`.
No vanishing of the linear term at a curved base is presumed.

The [replica criterion](Su2Exchange/GaugeCriterion.lean) bounds the full
rooted fourth coefficient by a constant times the squared coupling given
the stated gauge-coordinate estimates. It includes the positive lifted
Pfaffian, both replicas and all endpoints. A uniform one-copy exponential
moment and small local interaction estimates for the transformed physical
measure still have to be proved. C07.2 and the all-scale integral in C11.2
remain open.

## Independent research metric

[The 103 gates](../../overlap_construction_lean_coverage_20261230/GATES.md)
are the leaves of [map 1.40.0](../../../milestones/ledger.json).
An unsplit gate has the recorded weight. Each child weight is its own
`credit_units` divided by its immediate parent's `credit_divisor`.
Every split preserves weight and the leaves add to exactly 100.
This diagnostic leaves all scientific assessments and grades unchanged.

| Allocation | Evidence for a leaf of weight $w$ |
| --- | --- |
| 10 | $w/10$ times the fraction of distinct acceptance clauses with a checked component. One clause counts at most once. |
| 30 | $3w/10$ when the whole route-specific local conclusion is proved in Lean. |
| 40 | $4w/10$ when those hypotheses are discharged from the same physical data in the joint proof, with kernel replay. For a limit claim this must include the actual history and its estimates. |
| 20 | All 103 leaves in one unconditional physical theorem with the same history and a fresh kernel replay. No partial award. |

A route alternative fills the common obligation only once. In A05 the direct proof
settles the choice in clause 1 through clause 2. The 101 covered clause slots include
that alternative, not a separate proof about the native regulator. A06 proves both
finite-matrix sufficiency and removal of the auxiliary polynomial.
A09 has clause components only. Clause 2 already had a component in the
baseline. The explicit mass term and exact massless symmetry in clause 3 fix
the route without using a Wilson tuning alternative.
B03 uses only the prelimit parts of clauses 1, 3 and 4. B04 and B05
use the Euclidean route. No Wilson alternative has been counted as a
second proof.
B06 now includes both the joint expansion and fixed-period comparisons.
B07 has components for clauses 1, 3 and 4. A complete B07 award would require
the actual B02 estimate as well.
The scope interpretation is the author's, subject to independent review.
Neither filenames nor axiom counts supply scope.

The starting [component crosswalk](../../overlap_construction_lean_coverage_20261230/README.md)
records 48 of 322 clauses. Its declaration anchors and blobs are rechecked.
The historical proofs outside this replay retain their crosswalk status.
Their kernel closures have not all been rebuilt here.

$$
\frac{265}{12}\frac1{10}=\frac{53}{24},\qquad
\frac{499}{120}+\frac{63}{10}+\frac{42}{5}+0=\frac{2263}{120}.
$$

[Current table](score.tsv) · twenty gates A01–A08, B01, B04–B06, C01–C06, C08 and C10 of combined weight 21.
The joint replay covers these twenty and the stated A09, B03, B07, C07 and C11 components. The full-theory award remains zero.

## Reproduction

Use Lean 4.19.0 and a materialized Mathlib environment matching the pinned
[Lake manifest](../../mass_gap_formal_20261227/lake-manifest.json).
Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
From this directory run the commands below, setting `E` to that environment.
Omit `--env "$E"` when using the built repository project.

```sh
python3 -I -B -W error verify.py --env "$E" --jobs 2
python3 -I -B -W error score.py --check
python3 -I -B -W error tests.py
```

[Verification log](receipt.txt). The first run rebuilt 797 project modules
at trust level zero in an empty directory. After checking the unchanged
source and object digests, the extensions compiled 31, 38 and 44 additional
modules at the same trust level. Every newly exposed statement dependency
was also compiled independently. All independent objects matched byte for
byte. The command above does a clean rebuild of the whole tree. [Replay](Replay.lean)
read the objects as data, checked the root type and the use of each supplier, and
sent 58,665 constants from 4,782 modules through an empty kernel environment.
Only `propext`, `Classical.choice` and `Quot.sound` occurred. This is a second run
of the Lean kernel, using the method of the [existing verifier](../../gap_of_theory_20261227/Replay.lean).
It is not a second kernel implementation. The short score command checks the
recorded replay, source pins, scope and arithmetic. It does not repeat the replay.

## Remaining work

Open gates require the nonzero center-flux sign, uniform estimates,
joint continuum and volume limits, reconstruction and the supersymmetric vacuum. In particular the
[scope correction](../../../milestones/CONSTRUCTION_SCOPE_CURRENT.md) for the
common frame and the E15.2/E16.2 threshold must be resolved within the proof.
Continuity in $m$ at fixed spacing supplies no diagonal limit or uniform
comparison of sharp source windows.
