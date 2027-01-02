# The vacuum ratio and the nearest complex mass zero

The following results concern the target doubled lattice, at every cutoff,
with an arbitrary finite positive gauge measure supported on regular links.
The measure may depend on the cutoff. It stays fixed as the mass varies.
All three criteria below refer to the same measure.

## Coefficient positivity before gauge integration

Let $D$ denote the overlap operator on the two-link field, $C$ the charge
conjugation matrix and $D_m=m I+(1-m)D$. Set

$$
P_U(m)=\frac{\operatorname{Pf}(CD_m)}{\operatorname{Pf}(C)}.
$$

[MassPolynomial](MassPolynomial.lean) expands the signed permutation sum
in the chosen pair ordering. Reality for real $m$ fixes a real polynomial
with $P_U(1)=1$. [MassComplex](MassComplex.lean) verifies the same
identity at complex arguments by polynomial uniqueness.
[MassSpectrum](MassSpectrum.lean) uses one unitary diagonalization of
$D^\dagger D$ at all masses. If its eigenvalues are $d_i\in[0,1]$, then

$$
P_U(X)^4 = \prod_{i=1}^{12N^4}\left(d_i+(1-d_i)X^2\right),
\qquad \deg P_U\le 6N^4.
$$

The [degree proof](MassDegree.lean) allows $d_i=1$.
To recover coefficient signs one must use more than the positivity
of this fourth power on the real axis. Normalize each real irreducible
factor $q$ of $P_U$ by $q(1)=1$. It divides one displayed quadratic.
If $d_i=0$ it is $X$. If $d_i>0$ the quadratic has no real zero.
Any nonconstant divisor then has degree two and equals the full
quadratic by its value at one. See [MassIrreducible](MassIrreducible.lean).
[MassPositive](MassPositive.lean) iterates this division, transferring
the scalar to the quotient at each step. Convolution gives

$$
[X^j]P_U\ge 0,\qquad
\sum_{j=0}^{6N^4}[X^j]P_U=1.
$$

This argument needs no inverse of $D$ and includes all zero-mode strata.

## Integration and the mass convention

Write $a_j=\int [X^j]P_U\,d\mu(U)$. The link map for $P_U$ is
fermionLinks throughout. [MassEvaluation](MassEvaluation.lean) expresses
each coefficient by Lagrange interpolation on $0,\ldots,6N^4$.
Each evaluation is integrable by regular-set compactness.
[MassLaw](MassLaw.lean), [MassVacuum](MassVacuum.lean) and
[MassSource](MassSource.lean) give

$$
Z(z)=\int P_U(z)\,d\mu(U)=\sum_{j=0}^{6N^4}a_j z^j,\qquad
a_j\ge0,\qquad a_0=Z(0),\qquad \sum_j a_j=\mu(\mathrm{univ}).
$$

For every real $m\ge0$ this equals the integral of the absolute value
in massPartition. The complex continuation integrates the oriented
polynomial. The additive convention gives, for $1+t\ne0$,

$$
\int\frac{\operatorname{Pf}(CD+tC)}{\operatorname{Pf}(C)}d\mu
=(1+t)^{6N^4} Z\left(\frac{t}{1+t}\right).
$$

[MassAdditive](MassAdditive.lean) handles a further arbitrary pair source
and its rescaling on the real interval. An identification of the two
mass variables without the scalar would change the raw vacuum.

## Three equivalent growth conditions

Take $N\to\infty$ with $Z(0)>0$ eventually. Constants and exponents
are independent of the cutoff. The following eventual conditions
are equivalent, allowing changes of those constants and exponents.

1. There are $m$ with $0<m\le1$, $m^{-1}\le N^b$ and $Z(m)/Z(0)\le C N^d$.
2. For every $0\le j\le 6N^4$, $a_j\le C N^{d+bj}Z(0)$.
3. For some fixed natural $b$, $Z(z)\ne0$ whenever $|z|<N^{-b}$.

For 1 to 2 use $a_jm^j\le Z(m)$. For 2 to 1 take $m=N^{-(b+1)}$.
The sum is at most $C N^d Z(0)\sum_{j=0}^{6N^4}N^{-j}\le2 C N^d Z(0)$
for $N\ge2$. The quantifier over orders is uniform up to the actual
degree. Separate fixed-order estimates do not give this condition.
See [MassNumeric](MassNumeric.lean), [MassCriterion](MassCriterion.lean)
and [MassGrowth](MassGrowth.lean).

For 1 to 3 write $B=C N^d$. With $|z|\le m$ the nonconstant terms obey

$$
m|Z(z)-Z(0)|\le |z|(Z(m)-Z(0)),\qquad
m\operatorname{Re}Z(z)\ge(m-(B-1)|z|)Z(0).
$$

Thus $\operatorname{Re}Z(z)>0$ on the closed disk $B|z|\le m$.
Eventually $C\le N$, so radius $N^{-(b+d+1)}$ works.
See [MassTail](MassTail.lean) and [MassZero](MassZero.lean).

For 3 to 1 let $r>0$ be any zero-free radius. With roots counted
with multiplicity, [MassDisk](MassDisk.lean) proves

$$
\frac{|Z(z)|}{Z(0)}
=\prod_\rho |1-z/\rho|
\le \exp\left(\deg Z\,|z|/r\right).
$$

Hence $6N^4m\le r$ gives $Z(m)/Z(0)\le e$.
[MassRadius](MassRadius.lean) chooses $m=N^{-(b+5)}$ when
$r=N^{-b}$ and $N\ge6$.

## Which physical estimate remains

[MassLimit](MassLimit.lean) applies to a complex scalar $B_N$ with

$$
\left|e^{-B_N(z)}Z(z)/Z(0)-1\right|<1
\quad (|z|<N^{-b}).
$$

This excludes zeros of the **bare** polynomial. No bound on the
size or derivatives of $B_N$ is needed. The resulting ratio feeds
the [simultaneous kernel and trace comparison](MinorBounds.md)
for arbitrary fixed ordered columns with polynomial field and test
weights. The auxiliary heat kernel itself has zero additive mass.

The [original two-source calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/895d1aa1723640e39f3d4e968dd3a5b33e5aa4ef/n1/research/native_referee_source_packet112_20261230/U03-U04-actual-variable-schedule-signed-two-mass-all-depth-generated-scalar-and-fixed-retained-source-budget-dec30.md)
describes such a residual on its own fitted history in the
[occupied-state convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/895d1aa1723640e39f3d4e968dd3a5b33e5aa4ef/n1/research/mass_gap_d01_vanishing_sea_mass_20261229/source.md).
The same-measure all-order estimates and terminal read on the doubled
target are still required. Positivity of the compensated massless
limit alone supplies no bound on $\mu(\mathrm{univ})/Z(0)$.
The retained local trace term also requires matching to the physical
action. These results do not certify Step 05 or Step 14.
