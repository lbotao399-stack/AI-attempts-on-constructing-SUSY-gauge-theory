# A two-product prediction bound

Use [the original pressure estimates](pressure.md) on
$e^{-B\alpha}\le m\le e^{-b_0\alpha}$, $B>b_0>0$ fixed,
$t=m/\sqrt{1-m^2}$. Let

$$
 d'=\lceil C_1\alpha/s\rceil,\qquad
 L=\lceil\alpha\ell^2\rceil,\qquad
 \eta=\ell^C\alpha^{-56/25},\qquad
 \delta=\ell^C\alpha^{-23/100}.
$$

Here $s$ is the **smaller** height of pressure.md.
Log powers may increase at a fixed number of estimates.
We keep the full $G$ links. Relative entropy and conditional
mutual information are in natural log units, variation distance
of probabilities is the supremum over events.

## Two separating buffers

In a coordinate direction separate cyclic intervals $E_1,E_2$
of at least $d'$ sites by two buffers of $d'$ sites, whose
union is $I$. Free link arrays $X_i$ in $E_i$ with both
ends at distance at least $d'/4$ from the buffers, keeping
all other links $W$. We prove

$$
 I_m(X_1:X_2\mid W)\le C N^3\eta .
$$

A second estimate concerns drawing a circular complex Gaussian
$z$ with covariance $2+B_t$ at the original links. For free
$X_1$ alone and $W_1$ its full exterior,

$$
             I_m(X_1:z|_{E_2}\mid W_1)\le C N^3\eta .
$$

These are estimates in the **summed** probability.
Replace $\omega$ in the compressed inverse argument of pressure.md
by $s$, which uses its pressure cost $\ell^C\alpha^{-3-3\epsilon}$
per site. Replace the Hermitian sign operator $A$ by its sign
polynomial through $\lceil C_2\alpha\rceil$ and form the Hermitian
square plus $t^2$, denoted by $K$. Choose $C_2$ such that
the error is $\le V^{-2}t^2$ by the exponential lower mass and
$\log V=O(\alpha)$. This costs $C/V$ in log determinant and
$O(V^{-2})$ in $B_t$ norm by positive order.
In the compressed inverse bound the polynomial has the same
uniform kernel moments. The compressed log price changes by
$O(1/V)$ since $|\Phi'(u)|\le3/u$. Its range $R$ after squaring
is less than $d'/10$ eventually.

Eliminate $I$. The Schur matrix and off-diagonal block are

$$
 \begin{pmatrix}L_1(X_1)&F'\\(F')^*&L_2(X_2)\end{pmatrix}\ge t^2,
 \qquad F'=-K_{E_1I}K_I^{-1}K_{IE_2},
$$

with all $W$ dependence understood. The off-diagonal block
depends only on $W$. Use the weighted inverse split on $I$
with $h=\alpha$ and distance from the rows coupled to $E_2$.
After removing the weights the norm error is at most
$C s^{-2}\exp(\alpha-cs(d'-2R-2))\le V^{-2}t^2$ by choosing
$C_1$ large. Thus the singular truncation $F_0$ at that
tolerance has rank $r(W)$ with

$$
 \mathbb E_m r\le C N^3(d'/\alpha)\ell^C\alpha^{-3-3\epsilon}
                  \le C N^3\eta .
$$

The new complement stays above $t^2(1-V^{-2})$ with the same
two determinant and inverse error orders. This is a sharpened
version of the [buffer comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_thermal_probe_bridge_dec24.md).
The pure conditional factors, since no plaquette meets both
arrays, including in the folded law. For $F_0=P Q^*$ the determinant
apart from the two determinants of $L_i$ is
$\det(1-(P^*L_1^{-1}P)(Q^*L_2^{-1}Q))$. Principal minors
and Cauchy–Binet expand it in at most
$\sum_{\substack{0\le j\le r\\\mathrm{minor\ sizes}}}\binom rj^2
\le4^r$ separate products.

For completeness, a nonnegative sum $f$ of $n$ separate
products, allowing signed summands, gives probability density
proportional to $f^{1/4}$ dominated by $2^{1/4}n$ times a
product probability. Normalize nonzero rows by the fourth
power of the integral of their absolute fourth root.
In the row span modulo null functions these normalized rows
have bounded coordinates, by continuity and a positive minimum
of this integral on the Euclidean unit sphere. Select a row
basis whose absolute coordinate determinant reaches at least
half the supremum. Every normalized row has coordinate
magnitudes $\le2$ by determinant replacement. Take fourth
roots and sum the basis densities. Use their mean as second
factor and the first marginal as first. The approximate
Pfaffian uses exactly the fourth root. Restoring its determinant
error costs $O(1/V)$ in log ratio. Relative entropy to any
product dominates mutual information. The conditional estimate
$r\log4+(\log2)/4+C/V$ needs no measurable selection of a basis.
Averaging proves the first assertion.

For the second, resample $X_1$ conditionally, independently
given $W_1$. The approximate $E_2$ inverse differs from
$t^2L_2^{-1}$ in scaled units by a matrix of rank $\le r(W)$
by the Schur formula. The error in the true block costs
$O(V^{-2})$ in norm. Hence the expected squared Hilbert–Schmidt
difference of the two $B_t$ blocks is at most $C N^3\eta$ by
their unit norm. For covariances $K_1,K_2$ in $[2,3]$ the
Gaussian divergence is
$\operatorname{Tr}(H-1-\log H)$ for
$H=K_2^{-1/2}K_1 K_2^{-1/2}$, bounded by
$C\|K_1-K_2\|_{\rm HS}^2$ by scalar calculus. Convexity in
the reference density now proves the assertion.

## One window with all probe sites

Free all axial bonds on one parity of transverse lines over
$L$ consecutive starts. Parity uses the sum of the other
three coordinates. Given the exterior $W$, the pure law
$\mu_W$ factors over the free bonds and fixes their components
by the incident faces. For the full array $X$ and the full
Gaussian $z$ above,

$$
  \mathbb E_m D_{\rm KL}(\mathcal L_m(X\mid W,z)\Vert\mu_W)
                                     \le C N^3\delta .
$$

With no Gaussian, place $M$ translates spaced by $16d'$ over
a quarter period, $cN/d'\le M\le CN/d'$. Given their common
exterior the pure conditionals still factor with all staples
fixed. The chain rule bounds the sum of marginal divergences
by the bulk divergence of pressure.md. Adding all the other
windows to each conditioning costs at most $C N^3\eta$ for
each by the two buffers, enlarging the tested interval by
$d'$ on both ends. Translate with spin signs and divide by
$M$. The price is at most
$C N^3\ell^C(d'\alpha^{-199/100}+\eta)$ as required.

For the full probe we give the local change estimate also on
the window, as in [the response calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_thermal_probe_response_dec24.md).
Put $T=t(A-it)^{-1}$, so $\|T\|\le1$ and $\Im T=B_t$.
Enlarge the window by $d'$ on both ends to $J$, and once
more to $I$. With site restrictions understood,

$$
   (A^2+t^2)_{II} T_{I,*}
       =t(A+it)_{I,*}-(A^2)_{I,I^c}T_{I^c,*}.
$$

For the first term apply the unweighted split and for the
second the weighted split with distance to $I^c$, both at
$h=b_0\alpha/8$. Increase $C_1$ so $e^{-csd'}\le t$.
Then $T_{J,*}$ has a remainder of norm $Cs^{-2}e^h t$
and removed rank of expected size $\le C N^3\eta$. The
same holds for its adjoint version using $T^*$.
After a conditional resampling, indicated by primes,
$A'-A$ is supported on $J$ on both sides up to
$C e^{-c'd'}$ in norm by the sign paths. In

$$
                T'-T=-T'(A'-A)T/t
$$

insert those two splits. The small product has rank at most
$C N^3 d'$ and norm at most $C s^{-4} e^{2h} t$.
The terms with a removed rank have total expected rank
$\le C N^3\eta$. Use norm two for the actual difference
on these singular directions. The two residual squared
Hilbert–Schmidt costs are bounded by
$C N^3 d's^{-8}e^{4h}t^2+C V e^{-2c'd'}/t^2=o(N^3\eta)$.
Use the Gaussian comparison above and the information
chain rule to obtain the displayed inequality.


## Haar reference in each component

For a free line write $q_i$ for the pure product density
of its $L$ bonds relative to Haar in the specified coset.
Each good bond has density at most $C\alpha^{d/2}$ and
at least $c\alpha^{d/2}$ on a ball of radius $c/\sqrt\alpha$
about its minimizer, with $d=\dim G$. Here the six staples
must agree within a sufficiently small fixed distance.
This follows from [the chart and convolution argument](paths.md)
without a fermion tilt. At half or more good bonds, split
the product into two parts with at least $L/4-1$ good bonds
each. Two-norm contraction and convolution give
$\|q_i-1\|_\infty\le C\alpha^{d/2}e^{-cL/\alpha}$.

For a rough threshold away from one, on simple factors
[the pure replacement estimate](gluing.md) gives a log
moment $\le C V e^{-c\alpha}$ for a sufficiently small
multiple of the sum of
$\mathbf1_{\rm rough}(\alpha+1/D_p)$, where $D_p$ is
the face margin there. Expand in distinct marked faces
and choose the multiple smaller than both exponential
rates. This is uniform in the component and correction
indices. Apply the entropy inequality
$\mathbb E_m Y\le D_{\rm KL}(\mathbb P_m\Vert\mathbb P_{\rm g})
+\log\mathbb E_{\rm g}e^Y$ and translate. On toral factors
the law at fixed indices is purely bosonic, so the single
rough-mark bounds of [neutral.md](neutral.md) suffice.
A rough toral or simple mark with another block near its
margin can be paid separately, since away from the rough
threshold the latter margin has a fixed lower bound.
Thus per face

$$
        \mathbb E_m\mathbf1_{\rm rough}(\alpha+1/D_p)
                            \le C\ell^C\alpha^{-199/100}
$$

using the least block margin. Each failed bond forces some
incident rough face. The probability of fewer than half
good bonds is at most $C\ell^C\alpha^{-299/100}$ by counting.
At a candidate first bond use the least actual incident
margin $D_*$. The ball of radius $c D_*$ preserves half
of it. The lower collar bound and ball volume give
$\log\|q_i\|_\infty\le C(1+\alpha+
\sum_{\substack{p\\\mathrm{incident}}}\mathbf1_{\rm rough}/D_p)$,
since further convolution cannot increase the supremum.
Consequently $\mathbb E_m\log\|q_i\|_\infty
\le C\ell^C\alpha^{-199/100}$ and
$\mathbb E_m\|q_i-1\|_1\le C\ell^C\alpha^{-299/100}$.
For zero-dimensional groups the coset is a singleton.

For a test bounded by one depending on a specified free line
through its product and on at most $q$ other free lines,
replacing that product by independent coset Haar costs

$$
                           C(1+q)\sqrt\delta .
$$

Indeed assign independent priorities to lines. Conditional
on the target priority $u$, keep the preceding lines, and
compare the target conditional given these and the exterior
with the pure one. Fill the remaining lines with the pure
conditional products in both experiments. The integral over
$u$ of the expected target divergence is at most $C\delta$
by the one-window estimate, the chain rule and parity-preserving
translations with restored seams, transitive on those lines.
The mean reading change as a function of $u$ is polynomial
of degree $\le q$ by the Bernoulli choices. Its squared
integral is at most $C\delta$ by Pinsker. Evaluation at
one costs $q+1$ in two-norm by the shifted orthonormal
Legendre polynomials. At one the other links have their
actual marginal. Use the pure product estimate to conclude.

For a pair of columns of norm at most one depending within
the window only on the target product, the first once in
a semisimple adjoint, the second independent, the same
$C\sqrt\delta$ bound holds for their expected cross reading
of $B_t$. Condition now also on $z$, reading
$v^*zz^* w-2v^*w$. No other free line is needed. At the
physical field this has the desired expectation. After
replacing the line with pure bonds using only the staples,
sample the Gaussian still on the original field. Both
readings have bounded second moment since the replaced
columns are independent of the Gaussian given the original
links. Hellinger Cauchy–Schwarz thus bounds the expectation
difference by $C\sqrt\delta$ from the same chain rule
(the squared distance of square roots is at most the
relative entropy). The pure-to-Haar error uses the unit
bound after Gaussian integration. A single semisimple
adjoint averages to zero in any coset.

## Joining two products before taking the bound

Take $2^k$ windows of $L$ starts spaced by $16d'$ on the
same parity of lines with $16d'2^k\le N/4$, $k\ge1$.
Group them in consecutive dyadic blocks. Denote by $Y_{J,i}$
the full product on line $i$ from the first to last bond
of block $J$, retaining every intervening link.
Let $W$ fix all links except the free bonds. Randomly
order the $P=N^3/2$ lines. Write $\mathcal F_i$ for $W$
and all earlier lines across all windows. We use the
following consequence of [rotation loss](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_thermal_probe_rotation_dec24.md)
and [the binary chain](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_thermal_probe_chain_dec24.md),

$$
 \sum_{\substack{0\le h\le k\\\mathrm{heights}}}
 \operatorname{av}_{J:\,|J|=2^h}\frac1P
 \sum_{\substack{i\\\mathrm{lines}}}
 \mathbb E_m\|\mathcal L(Y_{J,i}\mid\mathcal F_i)
                         -\mathrm{Haar}_{J,i}\|_{\rm TV}^2
                         \le C(\delta+(k+1)\eta).
$$

Here $\mathrm{Haar}_{J,i}$ is the fixed conditional coset
probability. The height-zero divergence from it is bounded
on average by $C\delta$ by first giving all other windows,
using the single-window estimate, projecting to its product
and adding the expected log supremum of $q_i$. At positive
mass all the finite conditional divergences used below are
integrable by the deterministic bounds on $p_m$ at fixed
cutoff and the pure log estimate.

For two adjacent children condition on $\mathcal F_i$,
absorbing the frozen connector and any component actions
into the two group variables $X,Y$. Fixed coset identifications
turn the product into $Z=XY$ on the **connected** group $H$
by translations and conjugation. For divergence $D_X$ to Haar,

$$
 \|\mathcal L(Z)-dg\|_{\rm TV}^2
 \le C\{(D_X+D_Y)/2-D_Z+2I(X:Y)\}.
$$

Indeed the braces equal $I(X:Y)+(I(X:Z)+I(Y:Z))/2$ by
Haar-preserving transformations. If $e^2$ is the sum of the
three informations, Pinsker and conditioning give mean
distance $\le\sqrt2 e$ of $x\mathcal L(Y)$ to $\mathcal L(Z)$
and likewise for the right translations. For $u=32e<1/100$
let $A_0$ consist of $x$ with distance at most $u$. It has
mass $\ge15/16$ in the first marginal. Choose a good right
translation by $y_0$. Then $\mathcal L(Z)(A_0 y_0)\ge15/16-u$,
and every $xx'^{-1}$ for $x,x'\in A_0$ moves $\mathcal L(Z)$
by at most $2u$. A translation moving it by $5u$ would
give disjoint sets $A_0 y_0$ and its translate with masses
summing to more than one. Translation continuity in one-norm
and connectedness bound all changes by $5u$. Average over
Haar, handling zero by continuity and larger $e$ trivially.

The first buffer estimate bounds the information of the
whole free array of one child with all other windows given
$W$ by $C P\eta$. Enlarge the child's span by $d'$ on
each end. These buffers fit by the spacing. In the chain
rule over lines compare to the product of the two marginal
conditional laws, each using only its own earlier lines.
Dropping both marginal divergences bounds the sum of
conditional pair informations given $\mathcal F_i$ by
$C P\eta$. Project to the two products. The displayed
rotation inequality now telescopes in the height averages.

Choose a height $0\le h<k$ where the squared cost is at
most $C(\delta/k+\eta)$. Choose a parent $J$ of two such
children with the same bound averaged over the pair.
For free arrays $A',B'$ of this parent and the remaining
windows respectively, giving all of $B'$ before testing
the two products adds a total divergence at most

$$
 \sum_{\substack{i\\\mathrm{lines}}}
    I_m(A'_i:B'\mid W,A'_{<i},B'_{<i})
       \le I_m(A':B'\mid W)\le C P\eta .
$$

The first inequality drops the already revealed part of
$B'$ by the information chain rule. Add the outside
Gaussian from the first section with $E_1$ surrounding this
parent at margin $d'$. Its further information cost summed
over lines is at most $C P\eta$. Thus in the new conditioning
both children's squared marginal variation costs still
average to at most $C(\delta/k+\eta)$ by Pinsker. Their
pair information averages to at most $C\eta$ by the
inequality $I(X:Y\mid Z,W')\le I(X:Y\mid W')+
I((X,Y):Z\mid W')$, applied at each enlargement.
Average over the random order. By transverse translations
these bounds hold for any **specified** line, without a
test-dependent choice of the parent.

Let $R_i$ denote the semisimple adjoint of its parent product.
For the final conditioning $\mathcal A_i$,
the product of conditional mean matrices of the children,
with its fixed connector, has mean norm at most
$C(\delta/k+\eta)$ by Schwarz and Haar centering.
Its difference from the conditional mean of the product
costs at most $C\sqrt\eta$ in expectation by conditional
Pinsker. Hence

$$
          \mathbb E_m\|\mathbb E_m(R_i\mid\mathcal A_i)\|
                       \le C(\delta/k+\sqrt\eta).
$$

This order of operations is essential. Taking a square root
of the whole one-product variation bound would lose summability.
For columns supported on $E_2$, using only $W,B'$ and this
one product, once on one column only, expand their Gaussian
cross reading in the finitely many matrix units of that
rotation. Assume each coefficient column has norm at most
one. Truncate the resulting Gaussian linear forms at
$C\sqrt\ell$. Conditional on the actual field they have
variance $\le3$, so the error is at most $C\alpha^{-3}$
for a sufficiently large constant. The truncation uses
columns with the product removed. Thus they are measurable
in $\mathcal A_i$. Using the preceding bound and removing
the Gaussian proves the cross estimate

$$
                  C\ell(\delta/k+\sqrt\eta)+C\alpha^{-3}.
$$

It uses a single parent anywhere in the specified band.
There is no simultaneous conclusion about every entry of
the inverse conditional on all other links.

