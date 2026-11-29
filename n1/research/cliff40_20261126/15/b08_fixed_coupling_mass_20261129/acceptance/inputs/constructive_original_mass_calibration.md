# Constructive and prescribed-measure calibration of the original Ward determinant

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/conditioning_research`. Task: original Wilson B08, Issue 149 /
`cliff40-15`, under Issues 104 and 15. Exact scientific input:
`30810e06fc34b9fec1fdde22d1fe6f96723cf292`.

**Status: bounded analytic result submitted for separate review.**
This strengthens the already accepted finite calibration. It does not locate
an interacting critical mass or satisfy the remaining actual-domain gate.
There is no proposed score change. All source bytes were fetched at the
input commit and checked against the immutable hashes in
[source_registry.json](source_registry.json); their original publication
commits are retained there.

## 1. Original physical quantities and imported estimates

Retain the complete compact Wilson gauge integral, the adjoint Wilson
Majorana field, every original clover leaf and spinor output, periodic gauge
links and spatial spin, and antiperiodic temporal spin. The assumptions are

\[
 3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad \beta\ge4,
 \qquad [m_-,m_+]\subset[-1/2592,1/2592],\qquad m_-<m_+.
\tag{1}
\]

The symbols have the meanings fixed by the
[original condition](sources/original_condition.md):

\[
 \widehat\delta
 =\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1
 =Z_N^2\delta,\qquad
 \delta=c_1\tau_2-c_2\tau_1.
\tag{2}
\]

Each product in (2) still has two independent complete gauge integrations.
Only its dependence on the original bare mass is used below. No selected
mass coefficient replaces the finite-mass functional.

The [accepted absolute anchor](sources/absolute_original_determinant_anchor.md),
equations (3), (4), and its physical normalization calculation, supplies

\[
 \deg_m\widehat\delta=12N^4-2N/3-1,
 \qquad
 [m^{12N^4-2N/3-1}]\widehat\delta
 \ge\frac{3072e^{-48\beta N^4}}{(10816\beta^2)^{2N/3}}>0,
\tag{3}
\]

\[
 0<Z_N(m,\beta)\le(8+1/2592)^{6N^4}.
\tag{4}
\]

The coefficient operation in (3) extracts the displayed power of the bare
mass. The [original normalization theorem](sources/wilson_mass_normalization.md)
also gives, throughout the real cap,

\[
 0\le\partial_m\log Z_N(m,\beta)\le\frac{6N^4}{1+m}.
\tag{5}
\]

The full degree is written explicitly in the conclusions; it is not replaced
by a new shorthand.

## 2. A fixed mass grid, with the exact physical normalization

At least one of the following fixed masses satisfies (7):

\[
 m_-+\frac{j(m_+-m_-)}{12N^4-2N/3-1},
 \qquad j=0,1,\ldots,12N^4-2N/3-1.
\tag{6}
\]

Here \(j\) is an integer grid index. The nodes are rational whenever the
prescribed endpoints are rational; they do not depend on polynomial roots.

\[
\boxed{\begin{aligned}
 \max_{0\le j\le12N^4-2N/3-1}
 \left|\delta\left(m_-+\frac{j(m_+-m_-)}{12N^4-2N/3-1},\beta\right)\right|
 \ge{}&
 \frac{3072e^{-48\beta N^4}(12N^4-2N/3-1)!}
 {(10816\beta^2)^{2N/3}(8+1/2592)^{12N^4}}\\
 &\times\left(\frac{m_+-m_-}{2(12N^4-2N/3-1)}\right)^{12N^4-2N/3-1}.
\end{aligned}}
\tag{7}
\]

There is a sharper directly evaluable normalization: replace the
right-hand side of (7) by

\[
 \frac{
 3072e^{-48\beta N^4}(12N^4-2N/3-1)!
 \left(\dfrac{m_+-m_-}{12N^4-2N/3-1}\right)^{12N^4-2N/3-1}
 }{
 (10816\beta^2)^{2N/3}
 \displaystyle\sum_{j=0}^{12N^4-2N/3-1}
 \binom{12N^4-2N/3-1}{j}
 Z_N\left(m_-+\dfrac{j(m_+-m_-)}{12N^4-2N/3-1},\beta\right)^2
 }.
\tag{8}
\]

Every partition function in (8) is the original complete physical
partition function at the displayed mass.

### Proof

For a polynomial of the degree in (3), interpolation on the nodes (6)
is exact. The denominator of the interpolation polynomial associated with
node \(j\) is

\[
 (-1)^{12N^4-2N/3-1-j}
 j!(12N^4-2N/3-1-j)!
 \left(\frac{m_+-m_-}{12N^4-2N/3-1}\right)^{12N^4-2N/3-1}.
\tag{9}
\]

Indeed each difference between two nodes equals their index difference
times the displayed grid spacing. Multiplying the positive differences
and negative differences gives (9). Comparing the leading coefficients
in the interpolation identity therefore gives the complete finite
difference, with all lower powers cancelling exactly:

\[
\begin{aligned}
 &\sum_{j=0}^{12N^4-2N/3-1}
 (-1)^{12N^4-2N/3-1-j}\binom{12N^4-2N/3-1}{j}
 \widehat\delta\left(m_-+\frac{j(m_+-m_-)}{12N^4-2N/3-1},\beta\right)\\
 &\quad=
 (12N^4-2N/3-1)!
 \left(\frac{m_+-m_-}{12N^4-2N/3-1}\right)^{12N^4-2N/3-1}
 [m^{12N^4-2N/3-1}]\widehat\delta.
\end{aligned}
\tag{10}
\]

Substitute \(\widehat\delta=Z_N^2\delta\) in the left side. Its absolute
value is bounded above by the maximum in (7) times the positive weighted
sum in (8). Using (3) proves (8). Using (4) and

\[
 \sum_{j=0}^{12N^4-2N/3-1}
 \binom{12N^4-2N/3-1}{j}=2^{12N^4-2N/3-1}
\tag{11}
\]

proves (7). This is a finite certificate from the original integrated
quantities; no interacting gauge integral has been numerically evaluated
in this packet. At \(N=36\), the certificate requires exactly
\(20\,155\,368\) grid nodes, so it is not represented as a cheap
numerical method.

## 3. Prescribed excluded mass measure

Choose any dimensionless excluded fraction strictly between zero and one;
write its full descriptive name in the formulas below. It specifies how
much of the interval may fail the following determinant margin. The cap
in (1) remains exactly \(1/2592\). The vertical bars surrounding a set in
(12) denote its ordinary one-dimensional Lebesgue measure, namely its
total length.

\[
\boxed{\begin{aligned}
 &\left|\left\{m\in[m_-,m_+]:
 |\delta(m,\beta)|<
 \frac{3072e^{-48\beta N^4}(12N^4-2N/3-1)!}
 {(10816\beta^2)^{2N/3}(8+1/2592)^{12N^4}}
 \left(\frac{\text{excluded fraction}(m_+-m_-)}{2(12N^4-2N/3-1)}\right)^{12N^4-2N/3-1}
 \right\}\right|\\
 &\hspace{35mm}\le\text{excluded fraction}(m_+-m_-).
\end{aligned}}
\tag{12}
\]

Thus the stated normalized margin holds on at least the fraction
\(1-\text{excluded fraction}\) of every prescribed interval in the cap.

### Proof, including disconnected sets

First consider the closed set of masses in the interval where

\[
 |\widehat\delta(m,\beta)|\le
 \frac{3072e^{-48\beta N^4}(12N^4-2N/3-1)!}
 {(10816\beta^2)^{2N/3}}
 \left(\frac{\text{excluded fraction}(m_+-m_-)}{2(12N^4-2N/3-1)}\right)^{12N^4-2N/3-1}.
\tag{13}
\]

Call this the below-threshold set, without introducing a new polynomial or
changing any physical function. If its length is zero the claim follows.
Otherwise choose its successive equal-measure quantiles, denoted
\(m_j\) for integer \(j=0,\ldots,12N^4-2N/3-1\). The endpoints are its
minimum and maximum. To justify this choice even when the set is
disconnected, its cumulative length is continuous and has Lipschitz
constant one. Each required value is attained at a point of the closed
set; on a complementary gap the cumulative length is constant, so a gap
endpoint can be selected. Consequently, for \(i<j\),

\[
 m_j-m_i\ge
 \frac{j-i}{12N^4-2N/3-1}
 \operatorname{length}(\text{below-threshold set}).
\tag{14}
\]

Interpolation at these quantiles again reconstructs the original
polynomial exactly. Its leading coefficient is the sum of its sampled
values divided by the products of all other node differences. Equation
(14) bounds the absolute value of the reciprocal product for node \(j\)
by

\[
 \left(
 \frac{12N^4-2N/3-1}
 {\operatorname{length}(\text{below-threshold set})}
 \right)^{12N^4-2N/3-1}
 \frac{1}{j!(12N^4-2N/3-1-j)!}.
\tag{15}
\]

The exact sum of the last factors is

\[
 \sum_{j=0}^{12N^4-2N/3-1}
 \frac1{j!(12N^4-2N/3-1-j)!}
 =\frac{2^{12N^4-2N/3-1}}{(12N^4-2N/3-1)!}.
\tag{16}
\]

Multiplying (13), (15), and (16) cancels the factorial and every factor
of two and of the degree. It gives

\[
\begin{aligned}
 [m^{12N^4-2N/3-1}]\widehat\delta
 \le{}&\frac{3072e^{-48\beta N^4}}{(10816\beta^2)^{2N/3}}\\
 &\times\left(
 \frac{\text{excluded fraction}(m_+-m_-)}
 {\operatorname{length}(\text{below-threshold set})}
 \right)^{12N^4-2N/3-1}.
\end{aligned}
\tag{17}
\]

The strictly positive lower bound (3) forces the length to be at most
\(\text{excluded fraction}(m_+-m_-)\). Finally, by (2) and (4), every mass in the
normalized bad set in (12) belongs to the set (13). This proves (12).
No positivity of an individual current coefficient was used.

## 4. A wider-margin interval at the previously proved width

For every \(\text{excluded fraction}\) in section 3, there is a closed subinterval of
length at least

\[
 \frac{(1-\text{excluded fraction})(m_+-m_-)}{12N^4-2N/3}
\tag{18}
\]

on which the margin in (12) holds everywhere. At
\(\text{excluded fraction}=1/2\), this becomes

\[
 \boxed{\text{interval length}\ \ge
 \frac{m_+-m_-}{2(12N^4-2N/3)}},
\tag{19}
\]

\[
\boxed{\begin{aligned}
 |\delta(m,\beta)|\ge{}&
 \frac{3072e^{-48\beta N^4}(12N^4-2N/3-1)!}
 {(10816\beta^2)^{2N/3}(8+1/2592)^{12N^4}}\\
 &\times
 \left(\frac{m_+-m_-}{4(12N^4-2N/3-1)}\right)^{12N^4-2N/3-1}.
\end{aligned}}
\tag{20}
\]

The interval width (19) is exactly the accepted root-gap width. Its new
absolute margin is larger than the previously accepted margin by the
explicit factor

\[
 \boxed{
 (12N^4-2N/3-1)!
 \left(\frac{12N^4-2N/3}{12N^4-2N/3-1}\right)^{12N^4-2N/3-1}.}
\tag{21}
\]

The selected intervals in the two arguments need not be the same.

### Proof of the interval assertion

The closed set where the absolute polynomial is at least the threshold
in (13) contains the complement of the closed below-threshold set. It
therefore has total length at least \((1-\text{excluded fraction})(m_+-m_-)\). It has at most
\(12N^4-2N/3\) connected components. To see this without a reality
assumption on polynomial coefficients, subtract the square of the
positive threshold in (13) from \(|\widehat\delta|^2\) on the real
line. The result is a real polynomial of degree
\(2(12N^4-2N/3-1)\), with positive leading coefficient. Both exterior
half-lines have positive sign. Every additional bounded component of
its nonnegative set consumes at least two roots counted with
multiplicity: an interval requires entrance and exit roots, and an
isolated point requires an even-multiplicity root. If the two exterior
components are distinct, their finite boundary points consume two
further roots. If they are the same component, the nonnegative set is
the whole real line. There can therefore
be at most \(12N^4-2N/3\) components on the line. Intersection with the
prescribed interval does not increase this number.

Its components in the prescribed interval are closed intervals or
isolated points, so at least one has the length (18). The unnormalized
margin on that whole component and (4) imply the normalized margin.
Equations (19)--(21) follow by direct substitution and division by the
old bound. This construction does not claim the relative response bound
of the old selected interval on the new interval; that distinct question
is addressed next.

## 5. Simultaneous absolute and relative conditioning on positive measure

At least one quarter of the prescribed interval has both the absolute
margin (20) and

\[
 \boxed{
 \left|\partial_m\log|\delta(m,\beta)|\right|
 \le
 \frac{8(12N^4-2N/3-1)^2}{m_+-m_-}
 +\frac{12N^4}{1-1/2592}.}
\tag{22}
\]

There is a closed interval on which both hold everywhere, with length
at least

\[
 \boxed{\frac{m_+-m_-}{4(24N^4-4N/3-1)}.}
\tag{23}
\]

### Proof

Start from the closed superlevel set in section 4 with
\(\text{excluded fraction}=1/2\). Around the real part of each complex root of
the original \(\widehat\delta\), remove the open real interval of
radius

\[
 \frac{m_+-m_-}{8(12N^4-2N/3-1)}.
\tag{24}
\]

Roots are counted with multiplicity. The total removed length is at
most \((m_+-m_-)/4\), including any overlap or portions outside the
prescribed interval. The remaining closed set therefore has length at
least \((m_+-m_-)/4\). At every remaining point, the complex distance
to every root is at least (24). The exact logarithmic derivative of the
full factored polynomial gives

\[
 \left|\frac{\partial_m\widehat\delta}{\widehat\delta}\right|
 \le\frac{8(12N^4-2N/3-1)^2}{m_+-m_-}.
\tag{25}
\]

Since \(\delta=\widehat\delta/Z_N^2\), equations (5) and (25) give
(22). Removing at most \(12N^4-2N/3-1\) intervals increases the
number of connected components by at most that number. There are
therefore at most \(24N^4-4N/3-1\) components in the remaining set.
Its total length gives (23). The original determinant has a constant
nonzero sign on every positive-length component, and its original Ward
quotients are real analytic there.

This is a same-domain absolute and relative estimate. It does not
identify a common interval as the coupling changes, nor provide
adequate bounds for the complete renormalized source hierarchy on an
interacting tuning trajectory.

## 6. Novelty and exact remaining limitation

The imported theorem already gave a nonzero interval in every prescribed
mass interval. The new statements are the root-independent finite grid
certificate (7)--(10), the prescribed excluded measure (12), the
factorial improvement (20)--(21) at the old guaranteed interval width,
and their simultaneous absolute and relative form (22)--(23). They
concern the original complete physical determinant after both
independent integrations and the original physical normalization.

These conclusions still do not control the original Ward numerator

\[
 P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
 \qquad \mathfrak m=P/\widehat\delta.
\tag{26}
\]

In particular they give no sequence on which
\(N\mathfrak m_N(m_N)\to0\). For the logical limitation alone, the
one-variable algebraic fixture

\[
 \widehat\delta(m)=m^{12N^4-2N/3-1},\qquad
 P(m)=\widehat\delta(m)
\tag{27}
\]

has a positive leading coefficient and all the algebraic calibration
properties above, while its quotient is exactly one at every
nonzero-determinant mass. Its only numerator zero is also a determinant
zero. This fixture is not a Wilson measure or a claim about the actual
Wilson numerator. It verifies that the polynomial calibration argument
alone cannot establish the missing physical tuning assertion.

The full transfer anchor retains its \(e^{-48\beta N^4}\) factor, and
the determinant degree remains exactly the degree in (3). The factorial
improvement does not establish an adequate critical-domain margin,
critical root placement, an interacting renormalization-group trajectory,
or new general-theta credit. B08.2.2.1 was already complete at the input;
B08.2.2.2 and original B08 remain open.

## 7. Finite verification scope

[verify_constructive_original_mass_calibration.py](verify_constructive_original_mass_calibration.py)
checks exact finite-difference and interpolation identities, changing
physical-normalization weights, disconnected-set quantile spacing,
superlevel root multiplicities, simultaneous root-distance bounds,
the improvement factor, the non-tuning fixture, and source hashes.
Its declared finite fixtures are not evaluations of the original compact
interacting integral and do not prove the arbitrary-volume assertions.
The general statements are justified by the analytic arguments above and
require a separately attributed analytic and scope review. No Lean or
external human verification is claimed.
