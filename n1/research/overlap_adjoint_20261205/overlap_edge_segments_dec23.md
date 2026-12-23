# Long straight segments beside local Majorana coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Regulator, probes and interval of masses](overlap_edge_target_dec23.md).
Use [the inverse margin estimate (1), (7)](overlap_exponential_collar_dec23.md).

## 1. Localization before any rotation

Use a fixed number of insertions, including individual fine link
derivatives of $S$ or its gauge and Majorana summands. In bounds
below $C\beta^D$ denotes some fixed power depending on these
orders. An error bounded at each position by
$C\beta^D e^{-c\beta^2}$ remains negligible after all the position
sums and physical powers, since $\log N\le C\beta$. In fact the
error is smaller than every fixed power of $1/N$. Retain all path
matrices outside the following localization.

At fixed links use the original Gaussian contraction with field
covariance $-D_m^{-1}C^{-1}$ and unit vacuum after factoring out
$p_m$. This is possible everywhere on positive gauge density by
the lower mass bound. Products of fixed entries cost at most
$C m^{-D}$. A kernel $D_m$ at a specified site, its positive-order
derivatives marked on links, and entries of $D_m^{-1}$ may be
replaced with negligible error by finite range polynomials depending
only on links in a radius $C\beta^5$ of their starting point.
A derivative kernel vanishes in this approximation unless every
mark and both sites lie on a path of length at most $C\beta^5$.
More precisely the radius for $D_m$ and its fixed derivatives can
be taken $C\beta^2$.

Indeed use $\lceil\beta^2\rceil$ terms of
[the uniformly holomorphic series §§1–2](marked_locality.md),
blob **0b5c0f5b8866befacdf4454b1467a008cdf697c7**.
The operator error including any fixed list of derivatives is at
most $C e^{-c\beta^2}$ by the common neighborhood and Cauchy,
and the degree in the nearest-neighbor Wilson kernel is at most
$2\lceil\beta^2\rceil+1$. For the real inverse first truncate
$$
 D_m^{-1}=D_m^\dagger
      \sum_{j\ge0\ {\rm geometric\ series}}(1-D_mD_m^\dagger)^j
$$
after $\lceil\beta^3\rceil$ terms. The tail norm is at most
$m^{-2}\exp(-m^2\lceil\beta^3\rceil)$. In these terms replace
$D_m$ by the polynomial just specified. Telescoping each power
costs at most $C\beta^6 e^{-c\beta^2}$ in the full sum since
each factor has norm at most $1+C e^{-c\beta^2}$.
This proves the locality statements also at a seam. Before any
site sums the ordered kernels of $D_m$ with finitely many fixed
marks obey in addition the bound
$$
     \big|(X_1\cdots X_i D_m)(y,z)\big|
                           \le C_i e^{-c_i L},                     \tag{1}
$$
where $L$ is the shortest path length between the sites visiting
the indicated bonds in **any** order. Truncate the same series
strictly below this length and use its tail, increasing the
constant at bounded length. The derivative bound follows in
coordinates for the original ordered changes by Cauchy on a
fixed smaller disk, even at repeated marks. Thus for one mark
both site sums of the absolute matrix entries are uniformly
bounded. For two marks there is an extra factor
$C e^{-c\,{\rm dist}(h,h')}$ by reserving half the exponent.

In particular a contracted fermion coefficient at fixed positions
is a sum of at most polynomially many terms after localization.
Each term uses boundedly many local neighborhoods of radius at
most $\lceil\beta^6\rceil$ near its specified labels, with a
pointwise polynomial bound. The neighborhoods include every
site of a local gluino slot in a differentiated action, and all
endpoints of propagators used in the term. A nonzero approximate
propagator joins endpoints at most $C\beta^5$ apart.
Errors may first be summed crudely over any fixed number of fine
site indices. Equation contacts with other fields are evaluated
**exactly before** replacing kernels. Multiplication by any fixed
number of local log derivatives of the convolution is allowed
under the integral, by Hölder and (7) of the inverse margin estimate.

## 2. A conditional comparison in the original law

Take a straight segment of length at least $c_0\beta^{10}$ with
$c_0>0$ fixed, and length at most $b$, avoiding the neighborhoods
of §1. Inside it select $q=\lceil\beta^3\rceil$ bonds spaced
at least $\beta^6$ apart. They can be chosen in its middle
half for large $\beta$. No face uses two such bonds. Given their
exterior, the allowed link sets are a product of the intersections
of six angular balls of radius $\alpha$ about the staple centers.
The domain is a product of geodesically convex sets since
$\alpha<\pi/2$ on the unit quaternion sphere. On fibers with
positive density, choose reference values inside these sets.

On any such product the oscillation of a single derivative
$X_h\log p_m$ at one selected bond under arbitrary changes of all
other selected bonds is at most $C e^{-c\beta^2}$.
Indeed
$$
              X_h\log p_m=\tfrac12\operatorname{Re}
                             \operatorname{Tr}(D_m^{-1} X_hD_m).
$$
The truncated trace in §1 depends only on the radius $C\beta^5$
near that bond. Its error is negligible, even with the crude
dimension factor $12V$. Integrate the derivative along the
geodesic from the reference value to each bond in succession.
Thus the difference of $\log p_m$ from its reference value is
the sum of the individual differences at the reference exterior
up to $C q e^{-c\beta^2}$. The actual conditional law is within
$C e^{-c'\beta^2}$ in total variation of the product of the
one-bond laws obtained by freezing the other selected values at
their references. This uses the same gauge factors on the entire
product, and follows by bounding the density ratio both before
and after normalization. The conclusion is independent of the
reference choice. One may choose the first allowed quaternion
in a countable dense list on each positive fiber.

Use the good staple test of
[straight products §2](overlap_straight_grid_dec22.md).
The six centers must be within a small fixed chord $\delta$ of
one unit quaternion. Failure forces a face of deficit at least
$\delta^2/2$ for **every** value of the bond. The probability that
at least half of the selected bonds fail is therefore at most
$$
            2^q 6^q \exp(-c\beta q/2)
$$
by (1) of the inverse margin estimate with this fixed threshold,
since the witness faces are distinct. Here
$\log(1/m)\le(\log\beta)/4$ pays its mass condition.

For a good bond write $v_0$ for the unit direction of the sum
of the six centers. As in straight products §2, the Wilson
weight divided by its peak is
$\exp[-\beta|\sum_i v_i||v-v_0|^2/2]$ in the fundamental
quaternion variable $v$, with sum length between three and six.
Every convolution factor is bounded above and bounded below
by a positive constant on the ball of angular radius
$\rho=\beta^{-1/2}$ around $v_0$. The fermion log derivative
is at most $C/m$ in modulus by (1) and the inverse norm bound.
Its ratio to the value at $v_0$ is therefore between
$\exp(-C\,{\rm dist}(v,v_0)/m)$ and
$\exp(C\,{\rm dist}(v,v_0)/m)$, by convexity of the allowed set.
Since $1/(\beta m^2)\le\beta^{-1/2}$, completing the square
bounds the relative weight from above by
$C e^{-c\beta|v-v_0|^2}$ after division also by the central
fermion weight. It is bounded below by a fixed constant in
that ball. The density has supremum at most $C\rho^{-3}$
and dominates a fixed fraction of probability Haar restricted
and normalized on the ball.

The character estimate and Plancherel calculation
[straight products §2, formula (2)](overlap_straight_grid_dec22.md)
use just these two bounds. On the good exterior the ordered
product with all intervening links fixed is within
$C\beta^{3/4}\exp[-c(q/2-1)/\beta]$ of probability Haar in
total variation in the product comparison. The conditional
comparison and the bad-exterior bound prove a mean error at
most $C e^{-c\beta^2}$ for the true law.

## 3. Replacement in the insertion

Whenever all uses of a selected segment in the insertion are by
its **whole ordered product** or its inverse, replace that product
there by a fresh independent Haar argument. In particular an
arbitrary bounded function of finitely many terminal products is
allowed if it respects this condition. The change of the normalized
reading at fixed positions is at most $C\beta^D e^{-c\beta^2}$
times the test sup norm. First apply §2 at fixed exterior, including
the local polynomial coefficients. For the unbounded log
derivatives supported off the selected bonds, use Cauchy–Schwarz
on the bad exterior and the arbitrary fixed moments from (7)
of the inverse margin estimate. On the other exteriors the error
is uniformly exponentially small. Repeat for finitely many
bond-disjoint segments, freezing the independent variables
already inserted. Restoring exact local matrices after each
comparison costs only the errors of §1. These replacements
leave the action and all physical links in the measure unchanged.

In particular one occurrence in the adjoint and no other use of
a segment has negligible integrated value. This follows from
the absence of a fixed vector in the adjoint. Two occurrences
on the same prefix project onto the inverse color metric
times the dot product of the two inner vectors divided by
three, since the invariant second tensor is the scalar
multiple of that metric and the trace fixes the factor.
Use the bilinear metric throughout.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
