# A common smooth test before selection of the physical target

OpenAI Codex, 2027-01-01. D01.2. Use
[the sign construction §§1–3](../../research/overlap_adjoint_20261205/KineticTransport/weight.md)
with [warddisk](warddisk.md). For this realization
replace the example $\varphi$ of trajectory §1 by
the following single smooth positive-interior weight.
All three scales, both kinetic data and the two
Ward traces are otherwise unchanged. The proof of
conditioning on the original bump still applies
at mass zero. The quantitative conclusion of
warddisk (2) is for the realization here.

## 1. Finite sets before the fit

Fix $r$ first and use the original bump $b$ on
$K$ of warddisk. Enumerate its distinct interior
rational points $q_j$ by common denominator and
lexicographic order, and rational polynomials $P_j$
with infinite repetition. Put
\[
 H_j(y)=\prod_{i<j}|y-q_i|^2/|q_j-q_i|^2,\qquad
 a_j(P)=P(q_j)-\sum_{i<j}a_i(P)H_i(q_j),\qquad
 R_j=P_j-\sum_{i<j}a_i(P_j)H_i .
\]
Take positive dyadic $t_j$ so that on a rational
cube containing $K$, the sum of the $C^j$ bounds
of $t_j H_j,t_j R_j$ is at most $2^{-j-3}$.
Absolute coefficient sums with cube radii suffice.
For independent signs consider
\[
 \varphi=b\left(1+\sum_{j\ge1}t_j(\epsilon_j H_j+
                                      \epsilon'_j R_j)\right).      \tag{1}
\]
This is smooth, between $7b/8$ and $9b/8$, with
the same flat boundary. At $q_i$ only signs through
$i$ matter. Each finite physical mesh including
its divisions by $2,d$ has a computable **finite**
list of computable restrictions by enumerating
until all interior points occur. Computable real
values suffice in conditioning §1. No infinite
sign sequence must be computable.

Apply the exclusions of conditioning §2 with
the enumeration enlarged by this finite list at
every distance. Include the unperturbed bump too.
The residue estimates of calibration §3 are
strict for every such weight and its normalized
sum. The same compact derivative bound and
$399/398$ inverse slope work. Thus a full-measure
set of targets works simultaneously, including
the estimates of charged §5 with each weight's
own finite minimum. The actual gauge and wave
fit at zero does not use the sign choices since
all these Ward masses are exactly zero. The
vacuum selection of vacuum §4 can therefore
be intersected with these exclusions first.

## 2. Every tail is detected

For a functional $\mathcal F$ in warddisk §3
pulled back to $K$, infinitely many of the
numbers $\mathcal F(bH_j),\mathcal F(bR_j)$
are nonzero. Otherwise, past $m$ both would
vanish and for every rational polynomial $P$
choosing $j>m$ with $P_j=P$ gives
\[
              \mathcal F(bP)=\sum_{i\le m}
                          a_i(P)\mathcal F(bH_i).
\]
This depends only on the values at the first
$m$ points. For any compactly supported interior
test divide by $b$ and extend by zero. Approximate
on the cube in every fixed derivative norm by
rational polynomials. Indeed Gaussian convolution
approximates the zero extension with each finite
set of derivatives. For fixed convolution width
the exponential series on the two compact sets
converges uniformly with those derivatives,
so truncation and rational approximation suffice.
Use one diagonal sequence. Multiplying back by
$b$ contradicts the assertion away from the
first $m$ points in warddisk §3.

For fixed $\mathcal F$ choose nonzero coefficients
in the absolutely convergent series for
$\mathcal F(\varphi)$ successively at most one
quarter the preceding modulus. Holding the other
signs fixed, two selected sign sequences first
differing at any index have different sums since
the remaining selected tail costs at most one
third of this modulus. Thus at most one such
sequence gives zero, an event of probability
at most $2^{-k}$ for every $k$ under fair coins.

## 3. Order of choices

Take the common depths for vacuum §4. On the
target interval tabulate (1) of warddisk, using
the **left** sides at zero for each fixed period,
each $R=1,2,d$ and each test $b,bH_j,bR_j$.
Use no division by the weight sum. This countable
table is Borel at finite depth since the fitted
parameters and invariant spinor factors are
continuous, the latter invertible by columns
§3, and the numerators are finite integral
coefficients. Set excluded values to zero.
Compactify each real component by $v/(1+|v|)$.
Successively choose the first dyadic box of
side $2^{-j}$ in the first $j$ coordinates
containing infinitely many retained depths,
using disjoint endpoints. Retain its indices
and take the next larger one on the diagonal.
These choices are Borel by countable unions
and intersections. Invert finite limits and
use zero for endpoints.

At any eligible target refine along the
separated compactness selection of fixed §2
and warddisk §2 on the first integration,
retaining its fixed $q$ comparisons too.
These use the compensated vacuum bounds
at each selected period and across the cofinal
periods. They are available before choosing
any increasing order plateau. At the resulting
late periods all the tabulated limits are
finite and agree with the two functionals
at all three scales. Every subsequent refinement
preserves this equality.

For each period and scale the event that the
tabulated series is absolutely convergent,
has infinitely many nonzero signed coefficients
and sums to zero including the constant is
Borel in target and signs. Every target section
has sign measure zero by §2, irrespective of
whether this period is retained. Tonelli on
the countable union therefore permits fixing
one sign sequence for which almost every
eligible target avoids all these events.
Fix it **before** $x_*$. Then select such an
$x_*$ and take the indicated subsequences.
By continuity and §2 the six functionals
are nonzero on the cofinal tail for this one
weight. This is an existence selection. It
gives no numerical onset or a prescription to
change the test after observing a massive value.
