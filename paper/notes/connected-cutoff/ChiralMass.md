# The chiral source and the comparison vacuum

At regular links let $C$ be the charge matrix, $D$ the overlap and
$D_m=mI+(1-m)D$. Write $P_U(m)$ for the oriented gluino integral,
normalized at $D_m=I$. The identities below do not divide by $P_U(0)$.

## One insertion and all orders

[BilinearMass](BilinearMass.lean) proves the Euler identity by
differentiating a rescaling of all $12N^4$ Grassmann coordinates.
The two subtracted chiral bilinears summed over sites and divided
by two give $\frac12\lambda^T C\lambda-6N^4$.
[MassInsertion](MassInsertion.lean) computes the unnormalized insertion
as $(1-m)P'_U(m)$. Indeed $(1-m)D'_m=I-D_m$.

Use the original auxiliary field $\sigma$ and put
$Q=\frac12\sigma^T C\sigma$. [SigmaMass](SigmaMass.lean) adds $mQ$
to the exponent of the joint integral. For real $m<1$ put
$z=\sqrt{1-m}$. The matrix $T=\operatorname{diag}(z^{-1}I,zI)$
has determinant one and

$$
T^T\begin{pmatrix}
-(1-m)C & C \\ C & C(D-I)
\end{pmatrix}T=
\begin{pmatrix}
-C & C \\ C & C(D_m-I)
\end{pmatrix}.
$$

The shear $\sigma=\xi+\lambda$ diagonalizes the latter form into
$-C$ and $CD_m$. [SigmaCoefficients](SigmaCoefficients.lean)
compares coefficients on this entire interval. Writing $c$ for the
nonzero constant from the auxiliary integral and orientation gives

$$
\operatorname{fiber}_U(Q^j)=j!\,c\,[m^j]P_U(m),
\qquad 0\le j\le 6N^4 .
$$

The product is taken before averaging the auxiliary field. Replacing
each factor by its separate average would discard contractions at
repeated sites.

## Selection and growth

[AxialSelection](AxialSelection.lean) differentiates the continuous
rotation identity. An ordered product of auxiliary chiral bilinears
contributes only if the lattice index equals its total axial charge,
with signs $+2,-2$. With a marked insertion of charge $q$, a nonzero
order-$j$ term requires $\nu=2(j-2\ell)+q$ for some $0\le\ell\le j$.
In the unmarked sector $\nu=4k$ one has

$$
P_U(sm)\le s^{2|k|}P_U(m),\qquad
2|k|P_U(m)\le mP'_U(m)\qquad (0\le s\le 1,\ m\ge0).
$$

[SigmaParity](SigmaParity.lean) and [SigmaLaw](SigmaLaw.lean)
prove vanishing of every odd coefficient on the whole interpolated
Wilson family for the periods and cutoff of the index theorem.
[SigmaGrowth](SigmaGrowth.lean) normalizes the integrated fiber by
its vacuum. On growing lattices with positive vacuum and the above
support conditions, existence of an inverse-power mass satisfying
$2mZ'(m)\le Z(m)$ is equivalent to existence of $b,d,C$ independent
of the lattice and the order such that eventually

$$
|\langle Q^j\rangle|\le j!\,C N^{d+bj}
\quad\text{for every even }0\le j\le 6N^4 .
$$

The sector slope inequality is a lower bound. Neither it nor control
at every fixed order supplies this uniform upper estimate.

## A separate spectral route

[MassLow](MassLow.lean) gives a sufficient probability estimate
on the strip-tilted law reweighted by the positive vacuum at
$m=N^{-(d+3)}$. If the event
$\operatorname{ReTr}(1-D^*D)^{N^{2d}}\le1/2$ has probability at least
$N^{-q}$, the slope test holds at $t=N^{-(d+q+4)}$ for $N\ge8$.
The complement may include exact zero modes.

[MassHolonomy](MassHolonomy.lean) supplies a deterministic region.
If $\|1+T_i^N\|\le1$ for a covariant hop in one direction and
the adjoint plaquette deviations are at most $1/(120N^2)$, then
$D^*D\ge I/(10816N^4)$. For $N\ge50000$ this suffices for the
event with $d=3$. The probability of the region has not been
bounded below by an inverse power on the physical family.

## Signed site products

[SigmaSites.lean](SigmaSites.lean) proves the complete ordered site
expansion of the auxiliary mass source. With the existing spin order the
two summands at $x$ are

$$
F_{x,+}=\sum_{a=0}^2\sigma_{x,0,a}\sigma_{x,1,a},\qquad
F_{x,-}=-\sum_{a=0}^2\sigma_{x,2,a}\sigma_{x,3,a}.
$$

Each equals half of the corresponding plain bilinear. Expand the power
inside the fiber integral. In every ordered tuple, repeated sites and
coincident contacts are retained. Write $Z$ for the mass partition
and use its massless value as denominator for the signed expectations.
If the absolute value of each such normalized expectation of a product
of $j$ pairs is at most $K(Aj)^j$ for $1\le j\le 6N^4$, then

$$
0\le\frac{[m^j] Z(m)}{Z(0)}
\le K(2N^4 A)^j\frac{j^j}{j!}
\le K(2N^4 A\exp(1))^j .
$$

[SharpSites.lean](SharpSites.lean) applies this to the massless sharp
action and its massive comparisons. If $N\ge2$, $0<t\le1/2000$,
$0\le K\le N$ and $0\le2 A\exp(1)\le N$, the site bound gives
$Z(N^{-7})/Z(0)\le2$. Establishing the stated bound on the actual
ordered products remains open.

## Separated physical insertions

At a fixed gauge field let $D$ denote the overlap operator with the
specified cut. Use the same auxiliary Gaussian as in
`Paper.fiber_bilinear`. [ShearPair.lean](ShearPair.lean) proves the
one-pair formula in the presence of a preceding polynomial $Y$. Its
derivatives in the auxiliary variables on the two relevant rows of $C$
must vanish. Write $\langle\cdot\rangle$ for the unnormalized Berezin
integral with block kernel $(-C)\oplus(CD)$. The exact sign is

$$
\langle Y(\xi_p+\lambda_p)(\xi_q+\lambda_q)\rangle
=\langle Y\lambda_p\lambda_q\rangle
+C_{qp}\langle Y\rangle .
$$

The two mixed terms vanish by Gaussian integration by parts. In the
term with two auxiliary variables the derivative of $Y\xi_p$ contributes
$Y$ at the index $p$. The reversed order $qp$ in the contraction is
essential. For either chirality the spin and color sum of this term is
$-6\langle Y\rangle$.

[ShearSupport.lean](ShearSupport.lean) verifies the derivative condition
for all the other insertions at distinct sites and any polynomial in
the physical variables. [ShearWord.lean](ShearWord.lean) removes the
auxiliary field one site at a time. Each physical bilinear is even, so
moving it past the other factors gives no additional sign. The auxiliary
vacuum integral enters once for the whole word. It is nonzero and
independent of the gauge field. At a regular background the physical
Berezin integral can therefore be nonzero only when

$$
\operatorname{latticeIndex}=2\sum_j
\begin{cases}
1 & u_j=\mathrm{true},\\
-1 & u_j=\mathrm{false}.
\end{cases}
$$

This selection rule is for separated sites. Contact terms in the
auxiliary mass expansion above remain in place.

## Odd orders of the renormalized bilinears

[OddPhysical.lean](OddPhysical.lean) obtains distinct sites from
`Paper.TimeOrdered` whenever the sampled test is nonzero. The index
theorem supplies $B_0$ and, for each $B\ge B_0$, a positive admissibility
radius on lattices of side $M\cdot2\cdot B$ for every $M$.
Within this radius the index is divisible by four. For odd order the
charge sum is odd and the physical insertion vanishes pointwise on the
support of the gauge law. [OddMixture.lean](OddMixture.lean) expands
the mixing matrix without reordering the word. Either bilinear can mix
with the other. The statistics condition in the target excludes mixing
with the fermionic fields.

[OddComparison.lean](OddComparison.lean) takes a single smooth
`unitBump` inside that radius. For all positive sharp thresholds up to
the chosen radius (also bounded by $1/2000$), both correlations and the
entire centered comparison integral vanish at every finite cutoff,
even for different mixing matrices and different couplings. The proof
does not divide by a background-dependent Pfaffian. It says nothing
about vanishing of even bilinear correlations or the general mixed
supercurrent products.

## Statistics and the connected expansion

[StatisticsSelection.lean](StatisticsSelection.lean) counts the
fermionic letters $F_{\rho\sigma}\lambda_\alpha$ in the actual ordered
word. If this count is odd, the product changes sign under
$\lambda\mapsto-\lambda$. The Gaussian and the Berezin measure stay
fixed, so the integrand is zero at each gauge field, including singular
backgrounds and coincident sites. This argument needs no restriction
on the test function. With the chiral result it proves the full
one-point comparison for the target.

For products of single-site test functions $u_i$, require that two
distinct $u_i$ never be nonzero at the same position. Also require
the regularity and index property on the support of the gauge weight,
as supplied by `supported_index_four` for sufficiently small support.
[MomentSelection.lean](MomentSelection.lean) proves the two selection
rules on each increasing subword.

In the connected recursion an odd total charge forces at least one
block of odd charge. Applying the recursion to that smaller block
removes the entire term. The parity used for this argument is separate
from the Koszul sign. [ConnectedSector.lean](ConnectedSector.lean)
proves this for any additive charge on the ordered set of positions.

[ConnectedPhysical.lean](ConnectedPhysical.lean) applies the argument
to a mixed moment. In its exact partition expansion every surviving
block has at least two letters and an even number of fermionic letters.
A block containing only bilinears also has even length. This last
condition concerns the subword of that block, regardless of the other
blocks in the partition. For example a block with two fermionic
letters and one bilinear still needs an estimate. Every retained term
uses the original sign in `Paper.OrderedCumulants.sign`.

## Coincident sites

[ColourPair.lean](ColourPair.lean) orders the two spins as $(0,1)$
for the upper chirality and $(3,2)$ for the lower one. Write $X_p$ for
the resulting ordered gluino product at a triple $p=(x,u,a)$ of site,
chirality and colour. The reversal incorporates the sign in the lower
pair. Both contractions are $-1$.

For a list $v$ of $j$ site and chirality labels,
[ColourWord.lean](ColourWord.lean) gives the following physical
insertion for `sigmaSiteMoment`.

$$
\sum_{a:\{1,\ldots,j\}\to\{0,1,2\}}
\mathbf 1_{(v_i,a_i)\ \mathrm{all\ distinct}}
\prod_{i=1}^j (X_{(v_i,a_i)}-1).
$$

Before the shear, a repeated triple kills the word by nilpotence and
even commutation. For a new triple, the auxiliary derivative annihilates
all earlier pairs, and the last contraction supplies the subtraction.
This proves the formula by induction in the original multiplication
order. The same nonzero auxiliary factor multiplies the vacuum and the
marked integral. It cancels after gauge integration, even when individual
massless backgrounds have zero Pfaffian.

[ContactSelection.lean](ContactSelection.lean) proves the axial selection
rule with all of these contacts. In particular, take one site and
one chirality and let $B$ be its physical lattice bilinear, including
the original subtraction of six. For two and three copies, the physical
insertion multiplied by $2^j$ is respectively

$$
B^2+4B+12,\qquad B^3+12B^2+60B+96.
$$

Four or more copies give zero. Indeed there are only three distinct
colours. [ColourContacts.lean](ColourContacts.lean) also proves
$(B+6)^4=0$. At index in $4\mathbb Z$, writing $G$ for the original
Gaussian, the exact third-moment relation is

$$
\operatorname{Ber}(G B^3)
=-12\operatorname{Ber}(G B^2)-96\operatorname{Ber}(G).
$$

Thus the vanishing of the odd auxiliary insertion leaves contact
terms in the ordinary physical power.

## One ordinary physical moment at fixed order

Let $F$ denote the original charge form, $K=6N^4$, and $P_U$ the
normalized mass polynomial. [ChargeMoments.lean](ChargeMoments.lean)
adds a real source $t>0$ for $F$ to the massless physical integral.
The change of variables by $\sqrt{1+t}$ gives a determinant
$(1+t)^K$. With the fixed `massIntegral` orientation the result is

$$
(1+t)^K P_U\left(\frac{t}{1+t}\right)
=\sum_{i=0}^{K} [m^i]P_U(m)\,t^i(1+t)^{K-i}.
$$

Equality on this interval gives the polynomial identity. For each
$j\le K$, [ChargeBound.lean](ChargeBound.lean) integrates its coefficient
to obtain

$$
\mathrm{baseMoment}(F^j)
=j!\sum_{i=0}^j {K-i\choose j-i}\,\mathrm{massCoeff}(i).
$$

Every coefficient on the right is nonnegative. Each binomial weight
is at least one. With the principal-minor estimate in
[MinorBounds.md](MinorBounds.md), one physical moment at $j=4k$ now
bounds every absolute mixed integral at $k$ positions whenever $4k\le K$.
The unsubtracted moment includes powers of the volume. Its identity
alone gives no uniform estimate for the subtracted renormalized fields.

## The second moment of the subtracted field

Write $S$ for one half the sum over sites of both physical bilinears,
including the original subtraction in each. Thus $S=F-K$. At a
regular background, put $a_i=[m^i]P_U(m)$. The first two moments above give

$$
\begin{aligned}
\mathrm{amplitude}(S^2)
 &= K(K-1)a_0+2(K-1)a_1+2a_2
    -2K(Ka_0+a_1)+K^2a_0\\
 &= 2a_2-2a_1-Ka_0.
\end{aligned}
$$

[Susceptibility.lean](Susceptibility.lean) proves this before gauge
integration. On a law supported at index in $4\mathbb Z$, $a_1=0$.
If the integrated vacuum is positive, the normalized second moment
is $2\,\mathrm{massCoeff}(2)/\mathrm{massCoeff}(0)-6N^4$.

[SusceptibilityLaw.lean](SusceptibilityLaw.lean) applies the identity
on the same lattice to a fixed smooth Wilson cutoff and the sharp action
of the flow. The index theorem determines the common support window.
For each allowed period and both couplings the difference is exactly

$$
\chi_{\rm smooth}-\chi_{\rm sharp}
=2\left(\frac{\mathrm{massCoeff}_{\rm smooth}(2)}
              {\mathrm{massCoeff}_{\rm smooth}(0)}
       -\frac{\mathrm{massCoeff}_{\rm sharp}(2)}
              {\mathrm{massCoeff}_{\rm sharp}(0)}\right).
$$

Here $\chi$ includes all sites and equal times. The volume term
cancels. The difference of coefficient ratios has yet to be controlled,
and this identity does not isolate the strictly time-ordered terms.

## Positivity for every independent signed insertion

Fix a regular gauge field. Use $D$ for the massless overlap and $C$
for charge conjugation on components. Index the two-spin pairs as in
`Paper.pairs`, with the lower pair in order $(3,2)$. Introduce one
complex parameter $s_p$ per site, colour and chirality. Let $R$ be
diagonal with the same value $s_p$ on both members of pair $p$.
[PairGenerating.lean](PairGenerating.lean) uses the generating function

$$
F_U(s)=\frac{\mathrm{fiber}_U(\mathrm{gaussianOn}(C R))}
                 {\mathrm{sigmaConstant}}.
$$

This normalization is independent of the gauge field and of the sources.
The function is affine separately in each parameter. The proof uses
the square zero of the two-spin monomial. Its zeros are precisely the
singularities of the doubled matrix

$$
\begin{pmatrix} C(R-I)& C\\ C & C(D-I)\end{pmatrix}.
$$

[SourceKernel.lean](SourceKernel.lean) proves that these zeros avoid the
product of open right half-planes. Indeed a kernel vector $(x,y)$ satisfies
$x=(1-D)y$ and $Dy=-Rx$. The overlap relation implies

$$
(1-D)^*D + D^*(1-D) = D+D^*-2D^*D = 0,
\qquad
0=\operatorname{Re}\langle x,Dy\rangle
=-\sum_i \operatorname{Re}R_{ii}\,|x_i|^2.
$$

Strict positivity forces $x=0$, then $Dy=0$ and $y=x+Dy=0$.
This permits exact zero modes of $D$.

[SourceConjugate.lean](SourceConjugate.lean) factors out the two copies
of $C$. The doubled real structure intertwines the entrywise conjugate
of the remaining matrix with the matrix for $\bar s$. The pair labels
are crucial here because $R$ commutes with the real structure's spin
matrix. Singular sources therefore occur in conjugate pairs.

Fix the other coordinates at positive real values. Any nonconstant
one-coordinate slice now has a unique zero, which must be real and
nonpositive. Its values at two positive arguments have a positive real
ratio. The constant slice has ratio one. Starting at $s_p=1/2$ for all
$p$, the original scalar mass result fixes the sign. Moving one
coordinate at a time proves $F_U(s)>0$ on the positive orthant.

[SourceAffine.lean](SourceAffine.lean) proves that all iterated
coordinate differences between 1 and 0 are nonnegative on the closed
orthant. In an affine slice the difference is the slope, which is
nonnegative by positivity at arbitrarily large positive arguments.
[PairDifference.lean](PairDifference.lean) identifies each difference
at zero with the actual colour product in the fiber. Repeated triples
vanish. Summing over colours gives, for **every** ordered site and
chirality list $v$,

$$
\frac{\mathrm{fiber}_U(\prod_i\mathrm{signedPair}(v_i))}
     {\mathrm{sigmaConstant}}\ \ge 0 .
$$

[SignedVariation.lean](SignedVariation.lean) proves the corresponding
absolute sum identity. For a finite positive regular gauge measure,
$j\le6N^4$ and a positive integrated vacuum it reads

$$
\sum_{v:\mathrm{Fin}\,j\to\mathrm{Lattice}\times\mathrm{Bool}}
 |\mathrm{sigmaSiteMoment}(v)|
 = j!\,\frac{\mathrm{massCoeff}(j)}{\mathrm{massPartition}(0)}.
$$

With distinct sites the physical amplitude of the ordinary product of
the subtracted chiral bilinears is itself nonnegative. The factor
between that amplitude and the signed fiber above is exactly $2^j$.

## Strictly ordered correlations

[OrderVariation.lean](OrderVariation.lean) injects a strictly ordered
list together with a permutation into the set of all lists. The strict
order recovers the permutation, even if the time function on individual
sites is many-to-one. [SignedSymmetry.lean](SignedSymmetry.lean)
proves invariance of each signed product under this permutation.
Consequently the sum over time-ordered configurations uses at most
$1/j!$ of the full variation.

Let the test have strict time ordering and absolute value bounded by $M$.
Suppose the bilinear rows of the physical mixing matrix vanish on
the fermionic columns, and the absolute entries of the two-by-two
bilinear block are bounded by $D_Z$. For every sequence of chiralities
and $j\le6N^4$, [OrderedCorrelation.lean](OrderedCorrelation.lean)
proves for each regulator

$$
\left|\mathrm{latticeCorrelation}\right|
\le |a|^{4j} M (2 D_Z)^j
\frac{\mathrm{massCoeff}(j)}{\mathrm{massPartition}(0)} .
$$

The two theorems are `smooth_ordered_bound` and `sharp_ordered_bound`.
Each uses the coefficients of its own gauge law. The sum over input
chiralities is already included in the coefficient, so the only 2 per
insertion is the factor from the signed pair normalization. There is no
remaining permutation or lattice counting factor. The bound does not
require the mod-four index condition.

A uniform estimate on the scaled coefficient ratios is still needed
along the actual sequences. The result controls absolute size. Equality
of the two continuum limits would additionally require comparison of
the spatial distributions of these positive weights. Mixed fermionic
columns continue to use [the finite-prefix bound](MinorBounds.md).

## A common subsequence on separated windows

For a nonnegative integer $r$, retain positions $y$ satisfying

$$
\|y\|\le r+1,\qquad
y_i^3-y_l^3\ge (r+1)^{-1}\quad(i<l).
$$

[OrderedWindow.lean](OrderedWindow.lean) proves that each time-ordered
test in the target has its entire topological support inside one such
window. Compactness bounds the norm of the positions and the finitely
many reciprocal gaps. This also covers zero and one insertion.

[WindowPrice.lean](WindowPrice.lean) restricts the positive sum of
`sigmaSiteMoment` to the sites in this window, including every choice
of input chirality. Denote the resulting `chiralVariation` by $V_{j,r}$.
It is bounded by the normalized coefficient of order $j$ when $j\le6N^4$.
The localized bound for the norm of the test functional is

$$
|a|^{4j}(2D_Z)^j V_{j,r}.
$$

The restriction excludes all contacts and also pairs whose physical
time separation tends to zero. A bound on the full coefficient would
be sufficient but can include contributions absent from this window.

[WindowCompact.lean](WindowCompact.lean) realizes the restricted sum
as a continuous linear functional on continuous functions on a fixed
closed ball. [WindowLimit.lean](WindowLimit.lean) uses compactness of
bounded dual balls in the weak-star topology and separability of the
test spaces. The countable product runs over period labels, orders,
chirality strings and integer windows. The test functions themselves
are never enumerated.

[WindowLaws.lean](WindowLaws.lean) proves that if the displayed
quantity is eventually bounded for each fixed period label, order and
window, for both the sharp and smooth laws, then a **single subsequence**
gives convergent physical bilinear correlations for both regulators,
every order and every time-ordered test. Their couplings and mixing
matrices may differ. Each bilinear row must eventually vanish on the
fermionic block. The bounds may depend on the period, order and window.

The theorem leaves three distinct tasks for Step 14. The bounds need
proof on the fitted families. The two resulting limits must agree.
Products involving field strength and a gluino still require separate
estimates.

## Recovering the variation with one test

[WindowProbe.lean](WindowProbe.lean) constructs a real Schwartz function
$f$ for each order and window. It takes values in $[0,1]$, equals one
on window $r$, and has closed support inside window $r+1$. The numerator
is positive exactly on the interior of the larger window. Adding a
function positive exactly off the smaller window makes the denominator
strictly positive everywhere.

Let $D$ bound the moduli of the two-by-two bilinear block of $Z$.
Assume the rows have zero strength entries and take complex numbers
$w_u$ satisfying
$$
\sum_{u=\pm}w_u Z_{ud}=D \qquad(d=\pm).
$$
This only tests membership of the equal-weight direction in the row
space. [WindowTotal.lean](WindowTotal.lean) expresses the real part of the
measurement with row $(D,D)$ as the sum of the positive signed weights,
multiplied by $|a|^{4j}(2D)^j f$. There are no coincident sites on its
support. [WindowRows.lean](WindowRows.lean) expands the comparison row
back into the original rows. Writing $C_Z(u,f)$ for the correlation,
$$
|a|^{4j}(2D)^j V_{j,r}
\le \sum_{u\in\{\pm\}^j}\Big(\prod_i|w_{u_i}|\Big)|C_Z(u,f)|
\le (|w_+|+|w_-|)^j \max_u |C_Z(u,f)|.
$$
Thus bounded weights and bounded measurements of this one test for
each order and window give the local bounds used in the common
subsequence theorem. These are still estimates to prove along the flow.

[DenseTests.lean](DenseTests.lean) selects a countable family from
the image of actual test functions in each closed ball and lifts its
members to original tests with the same support restriction.
[WindowComparison.lean](WindowComparison.lean) proves that under the two
eventual local bounds, convergence of the regulator difference to zero
on this countable family implies the same for **every** time-ordered
Schwartz test. The selection is independent of both regulator sequences.
The proof uses operator norms on each ball and permits different lattice
spacings and volumes. Agreement on that family is still required.

## Common mass of the two gauge densities

Use $P=P_U$ for the oriented polynomial, $Z(m)=\int P(m)\,d\mu$
and $a_j=[m^j]Z$. [MassSecond.lean](MassSecond.lean) proves, for any
regular field and $m\ge0$,
$$
 P(0)(P(m)-P(0))\le m^2 P(m)[X^2]P .
$$
For a factor $X$ the left side vanishes. Multiplication of a remaining
polynomial $T$ by $d+(1-d)X^2$ multiplies its previous slack by $d^2$
and adds
$$
 (1-d)m^4T(m)\big(d[X^2]T+(1-d)T(0)\big)\ge0.
$$
This argument survives zero modes and involves no spectral gap.

For $Z(0)>0$ write $p=P(0),q=P(m),A=Z(0),B=Z(m)$ and
$r=\min(p/A,q/B)$. Since $p\le q$ and $A\le B$,
$$
 p/B\le r,\qquad
 rq=rp+r(q-p)\le qp/B+p(q-p)/A\le qp/B+m^2q[X^2]P/A .
$$
Treating $q=0$ separately and integrating gives
[MassOverlap.lean](MassOverlap.lean)'s comparison
$$
 0\le\int r\,d\mu-A/B\le m^2a_2/A.
$$
If the common mass is at least $\eta>0$ and $2m^2a_2\le\eta A$,
then $B/A\le2/\eta$. For $m>0$ the integrated polynomial has no
zero in $2|z|\le\eta m$.

[ReverseOverlap.lean](ReverseOverlap.lean) compares one RG step on
densities $p,q$ relative to Haar. Put $A=Tp(V),B=Tq(V)$. A sufficient
conditional bound at $V$ is
$$
 a A B\le T[\min(Bp,Aq)](V).
$$
When either push vanishes the comparison follows from positivity.
Otherwise dividing by $\max(A,B)$ gives
$a\min(A,B)\le T[\min(p,q)](V)$. The weighted version integrates
this estimate for a factor with integrable weighted product.
[OverlapPath.lean](OverlapPath.lean) uses the actual mesh kernels at
arbitrary depth $k>0$, preserving both masses. With nonnegative
per-step bounds $a_i$ and terminal penalty bound $b$, the fine common
mass is at least
$$
 \left(\prod_{i<k}a_i\right)
 e^{-2b|E_0|}\min\left(\int p,\int q\right).
$$
Here $E_0$ is the coarse edge set. The kernel gives the terminal factor.
Bounding the reverse factors for the two vacuum densities and bounding
the second coefficient relative to the vacuum remain open.
