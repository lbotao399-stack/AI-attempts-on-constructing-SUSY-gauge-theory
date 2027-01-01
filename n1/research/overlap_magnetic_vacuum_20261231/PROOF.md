# From the magnetic seams to the selected ring constant

All mathematical claims below concern the 4.19 model of [the lattice statement](../lattice_gap_statement_20261229/LatticeGap). The finite calculation does not identify a different discretization with this one. We retain the lattice size, ordered Majorana slots, scalar $Z$, and vacuum division of the original magnetic functional.

## 1. A reference configuration at zero mass

Set all the **stored** links to the identity. The transition matrices remain in the magnetic shifts. Their adjoint matrices are
$\operatorname{diag}(1,-1,-1)$ and $\operatorname{diag}(-1,1,-1)$.
For colour zero take axis one. For the other colours take axis zero. The row of the transition on the chosen axis acquires a minus sign after one circuit. [Seam](MagneticVacuum/Seam.lean) and [Power](MagneticVacuum/Power.lean) compute this action on every coordinate including the spin label.

Write $T_\mu$ for a unitary shift and $D_\mu=(T_\mu-T_\mu^*)/2$. If $D_\mu v=0$, then $T_\mu^2v=v$. On an even lattice $T_\mu^n v=v$. If all four equations hold we may evaluate the last identity at each coordinate using its chosen axis. The circuit then gives $v=-v$ at that coordinate. This proves [triviality of the joint kernel](MagneticVacuum/Common.lean). A single direction can still have periodic colours.

The adjoint transports commute even at a double seam. [Commute](MagneticVacuum/Commute.lean), [Gram](MagneticVacuum/Gram.lean) and [Kinetic](MagneticVacuum/Kinetic.lean) give

$$
J=\sum_\mu\gamma_\mu D_\mu,\qquad
J^*J=\sum_\mu D_\mu^*D_\mu.
$$

The four scalar quadratic forms on the right are nonnegative. Each vanishes on a null vector of $J$, so this vector is in the joint kernel just computed. Finite dimensionality gives invertibility. The Wilson even part commutes with $J$, so $X$ is normal. At the reference links the doubled lift is the identity, every plaquette lies in the positive collar, and the [gauge density](MagneticVacuum/Gauge.lean) is positive.

For $H$ the Hermitian Wilson matrix let $B$ be the binomial matrix of its slack. On this configuration $H^2=X^*X$. The [normality](MagneticVacuum/Normal.lean) and [inverse](MagneticVacuum/Inverse.lean) proofs establish

$$
D=\tfrac12(1+XB/16),\qquad D-D^*=JB/16.
$$

The binomial factor is invertible since the slack has norm below one. Normality of the overlap and invertibility of the difference therefore imply invertibility of $D$.

## 2. Ordered Pfaffian and integral

Use the same ordered Majorana matrix $C$ at mass zero. With $K=D^{-1}(1-D)$ choose $m=1/(2(1+\|K\|))$ and $Y=-mK$. Then $\|Y\|<1$ and the positive-mass matrix is $C(1-Y)$. Skew symmetry at both masses gives $Y^tC=CY$. The binomial congruence in [Endpoint](MagneticVacuum/Endpoint.lean) gives

$$
\operatorname{Pf}(C)=
\det(\mathrm{binMatrix}(Y))\,\operatorname{Pf}(C(1-Y)).
$$

Both factors are nonzero. We use the original charge orientation, the positive-mass magnetic nonvanishing result and the ordered Pfaffian congruence. The sign of the vacuum follows separately from the magnetic sign theorem, including at $m=0$. This avoids choosing a square root of a determinant as an orientation.

[Strict](MagneticVacuum/Strict.lean) identifies the empty word, proves positivity of its real part at the reference links, and proves nonnegativity of the weighted integrand everywhere. At a zero of the density this last step is immediate. The original weighted integrand is continuous on the compact configuration space. A positive neighborhood of the reference links has positive product Haar measure. Integrating the real part proves strict positivity for each real coupling. None of these steps gives the size of this neighborhood uniformly in $n$.

## 3. A signal on the same two axes

Let $F(i,N)$ be a hit, for instance $|I_{iN}(f,g)|\ge b\,\Re Z^P_{iN}$ with $b>0$, where $I$ is the original undivided plus pair. [Division](MagneticVacuum/Division.lean) gives the exact ratio identity and the unit. [Rectangles](MagneticVacuum/Rectangles.lean) proves the equivalence of

1. Some strictly increasing $p$ has arbitrarily large common cutoff hits on every finite prefix $p(0),\ldots,p(k)$.
2. Some strictly increasing $p,c$ satisfy $F(p(i),c(N))$ eventually in $i$, then eventually in $N$ for each such $i$.

For the forward implication choose $c(k)$ recursively above $c(k-1)$ meeting the first $k+1$ periods. In the reverse direction drop a finite prefix of $p$ and intersect finitely many eventual cutoff sets. For separate recurrence alone, take $F(i,N)$ to mean that $i$ is the first coordinate of the inverse Cantor pairing of $N$. Every period recurs, and no two different periods can meet. Conversely the event that $i$ is even illustrates how far the common-subsequence hypothesis is from an eventual assertion on the original axes. Both [examples](MagneticVacuum/Obstruction.lean) are logical tests of the quantifiers.

One may replace the first $k+1$ periods by the first $k+1$ finite blocks $W_j$ with $i\ge j$ on $W_j$. For each common cutoff at least one member of each block must succeed. The member may change with the cutoff. Take a converging subsequence of the binary hit vectors in the countable product of two-point spaces. Eventual agreement on each finite block makes the support of the limit unbounded. Enumerating increasing elements of that support recovers arbitrarily late simultaneous hits. This is [Blocks](MagneticVacuum/Blocks.lean).

For a fixed finite set of separated test pairs $t$, [Average](MagneticVacuum/Average.lean) also allows a single estimate on each block,

$$
 b\sum_{i,t} w_{it}\,\Re Z^P_{iN}
 \ \le\ \sum_{i,t} w_{it}\,|I_{iN}(t)|.
$$

The weights are nonnegative and at least one is positive. If every pair missed, the inequality would reverse strictly. A hit for some member of a fixed finite list suffices by finite intersection of the eventual smallness sets on every proposed refinement. See [Menu](MagneticVacuum/Menu.lean). The same proof would not apply to arbitrary new tests chosen at every cutoff.

## 4. Why the restriction works for existence

[Signal](MagneticVacuum/Signal.lean) asks for axes $p,c$ on which no further common refinement kills all separated pairs. [Selection](MagneticVacuum/Selection.lean) applies ordinary compactness on those axes and composes the increasing maps. The selection therefore retains detection. Under the separate A bounds, P pointwise bounds and exact plus identification, [Witness](MagneticVacuum/Witness.lean) takes a common refinement with iterated limits. Some fixed separated pair then has nonzero limit $u$. Its modulus is eventually at least $|u|/2$ in the same order of limits. This proves the reverse implication from detection to a single rectangular witness.

[Rules](MagneticVacuum/Rules.lean) and [Functional](MagneticVacuum/Functional.lean) obtain the unit independently of any pair. Suppose now the selected ring constant were zero. The vacuum two-point identity, auxiliary transfer and the matching of the plus field make the limiting P reading zero for **all** separated pairs on the same refinement. This contradicts detection by [Chosen](MagneticVacuum/Chosen.lean). The argument uses no sign condition on the nonempty insertion. [Sector](MagneticVacuum/Sector.lean) passes this one ring value through the disintegration used in existence. The construction makes no claim about a selection which skipped the successful periods.

## 5. Sources and scope

The Clifford, normality, binomial congruence and integral arguments adapt [the ordinary kinetic proof](../mass_gap_u02_original_denominator_20261228/ActualU2FlatKinetic.lean), [flat invertibility](../mass_gap_u02_original_denominator_20261228/ActualU2FlatInvertibility.lean), [the mass endpoint](../mass_gap_u02_original_denominator_20261228/ActualU2EndpointBridge.lean), and [the denominator argument](../mass_gap_u02_original_denominator_20261228/ActualU2DenominatorBridge.lean). The magnetic transport and sign inputs are [PeriodicAlgebra](../lattice_gap_dag_20261229/LatticeDag/PeriodicAlgebra.lean) and [FluxNonneg](../reconstruction_leaves_20261230/Recon/Proof/FluxNonneg.lean).

The consumer proof specializes [Xi](../lattice_gap_dag_20261229/LatticeDag/Xi.lean), [the sector construction](../lattice_gap_statement_20261229/LatticeGap/Root.lean), [FixedWords](../overlap_fixed_words_20261231) and [PeriodicTests](../overlap_periodic_tests_20261231). The new selection and the original periodic extraction use the same trajectory, labels, subtraction, mass and renormalization. Neither the finite positive denominator nor compactness supplies a nonzero interacting insertion. The other programme and family inputs remain explicit in the statement.
