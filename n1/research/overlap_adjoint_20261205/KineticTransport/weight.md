# Choosing the single Ward weight before the target

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 and C16.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 7a86c1a741db3f520b0188c5baca552b234e377e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7a86c1a741db3f520b0188c5baca552b234e377e).

The [additional review of #1611](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1611#issuecomment-8188422649)
distinguishes two choices allowed in [Spin §5](../../../milestones/overlap_spin_1_12.md).
The earlier fitted calibration uses the positive part of a quadratic.
Here we **declare a smooth weight** for an additional realization
of B08.1. This is an explicit change of the example used in
the record. No lower bound for that earlier nonsmooth test
is being inferred.

Use [Ward §§1–4](../../mass_gap_d01_vanishing_sea_mass_20261229/ward.md) with its original massless
inputs. Fix the rational $r=\rho_0$ there first and the closed
ball $K_r$ of [the AP reading §1](../overlap_antiperiodic_ward_dec25.md).
The four functionals of Ward (7) are continuous on smooth
weights supported in this ball and nonzero even on tests
avoiding any prescribed finite subset of its interior. We
use the latter property in full. The following construction
permits joint choice with [calibration](calibration.md).

* One smooth $\varphi$, supported in $K_r$ and positive
  throughout its interior, works for both distances, all
  cutoffs and all retained periods. Its rational mesh values
  are rational. For each finite mesh a computable **finite
  list** of rational restrictions can be specified before
  any choice of target or any limiting functional.
* After fixing this weight, almost every originally eligible
  target admits the massless selections for which the four
  evaluations in Ward (7) are nonzero on the cofinal period
  tail. These are the selections used in [the refit](ward.md).
  The same weight also works with the fixed gauge coefficient
  of [Start (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md).

## 1. Smooth tests with finite rational choices on each mesh

Enumerate the distinct rational interior points $q_1,q_2,\ldots$
of the ball in a computable order, for instance by a bound on
the common denominator and numerators with ties in lexicographic
order. For each $j$ use the polynomial
$$
 H_j(y)=\prod_{\substack{1\le i<j\\\mathrm{earlier\ points}}}
                    \frac{|y-q_i|^2}{|q_j-q_i|^2}.
$$
It is one at $q_j$ and zero at all earlier points. The squared
norm is the supplied Euclidean one in four dimensions.
All polynomial coefficients here are rational.
For bounds on derivatives through order $j$ take a fixed
rational cube containing $K_r$ in its interior. Sum absolute
coefficients of the differentiated monomials times the
corresponding powers of the largest coordinate modulus.
This gives computable bounds for the finitely many derivatives.

First construct a smooth function $b$ positive in the ball,
zero outside and rational at every $q_i$. Start with $b_0$
equal in the interior to
$$
       \exp\!\left(\frac{-1}{r^2/16-|y-r e_4|^2}\right)
$$
and zero elsewhere. Write $b=b_0(1+\sum_{\substack{j\ge1\\\mathrm{points}}}c_j H_j)$,
with the sum over the point enumeration. At step $j$ the
previous finite function at $q_j$ is a computable positive
real number. Choose a positive rational within
$b_0(q_j)2^{-j-3}/(1+\|H_j\|_{C^j})$ of it, using the
upper bound for the norm just given in the denominator.
Take $c_j$ equal to the required change divided by $b_0(q_j)$.
A rational enclosure with a strict inequality suffices
to find the change by a terminating search. The $c_j$
are computable reals. The specified rational value at $q_j$
is stored exactly. No comparison of equal computable reals
is needed. Every later term vanishes at this point.
All derivatives converge uniformly at each fixed order
since the terms from $j$ onward in order at most $j$
cost at most $2^{-j-3}$ per term with its own index.
The multiplier stays between $7/8$ and $9/8$ on the cube.
The zero extension is smooth because $b_0$ is flat at
the boundary.

Enumerate the rational polynomials in four variables with
infinite repetition as $P_j$. For any such polynomial $P$
subtract the interpolants successively, writing
$$
 \begin{aligned}
 a_i(P)&=P(q_i)-
       \sum_{\substack{k<i\\\mathrm{earlier\ points}}}a_k(P)H_k(q_i),\\
 R_j&=P_j-\sum_{\substack{1\le i<j\\\mathrm{earlier\ points}}}
                                   a_i(P_j)H_i .
 \end{aligned}
$$
Thus both $R_j$ and $H_j$ vanish on the earlier points.
Take a positive dyadic number $t_j$ so that on the cube
$t_j(\|H_j\|_{C^j}+\|R_j\|_{C^j})\le2^{-j-3}$,
using the same computable upper bounds. Use the family
$$
 \varphi(y)=b(y)\left(1+
     \sum_{\substack{j\ge1\\\mathrm{interpolation\ steps}}}
          t_j\{\epsilon_j H_j(y)+\epsilon'_j R_j(y)\}\right),
       \qquad \epsilon_j,\epsilon'_j\in\{-1,1\}.                     \tag{1}
$$
The multiplier is again between $7/8$ and $9/8$.
At the first $m$ points only the first $2m$ signs can
matter. For a given finite rational mesh enumerate until
all its interior points have appeared. Boundary values
and exterior values are zero. This proves the finite-list
claim, including the normalized restrictions whenever
the mesh meets the interior. In particular it covers
$f(ax)=\varphi(x/N)$ at $a=\ell/N$ for arbitrary
physical $\ell$ on the separate calibration family.

## 2. Every tail detects each required functional

Let $\Lambda$ be any one of the four real-linear functionals
of Ward (7) at a period on its stated tail. Suppose
$\Lambda(bH_j)=\Lambda(bR_j)=0$ for all $j>m$.
For every rational polynomial $P$ choose $j>m$ with
$P_j=P$. Expansion of $bP$ by the preceding formula gives
$$
      \Lambda(bP)=
        \sum_{\substack{1\le i\le m\\\mathrm{initial\ points}}}
                       a_i(P)\Lambda(bH_i).                        \tag{2}
$$
The right side depends continuously only on $P(q_1),\ldots,P(q_m)$.

For a smooth test compactly supported in the interior, divide
by $b$ there and extend by zero to the cube. This is smooth.
Rational polynomials approximate it in every fixed finite
derivative norm. Indeed convolve the zero extension on
$\mathbb R^4$ with normalized Gaussian kernels of widths
decreasing to zero. Derivatives act on the test and converge
uniformly by uniform continuity and the Gaussian tail.
For each fixed width the exponential series of the Gaussian
in the difference variable converges with all fixed derivatives
uniformly on the product of the cube and the compact support,
by the factorial denominator. Integrate a finite partial
sum and approximate its finitely many coefficients by rationals.
Increasing the derivative order gives a single approximating
sequence. Multiplication by $b$ now gives convergence in all
the test seminorms on the fixed support $K_r$. Thus (2)
would make $\Lambda$ vanish on every test supported away
from the first $m$ points, contradicting Ward §4.

Give all signs independent probabilities $1/2$ for the
existence argument. The absolutely convergent series for
$\Lambda(\varphi)$ has infinitely many nonzero coefficients
by the last paragraph. Choose a subsequence of nonzero
coefficients each at most a quarter the preceding modulus.
The sum of the later selected moduli is then at most one
third of the current one. With the other signs held fixed,
two choices first differing at this place have distinct
values by the reverse triangle inequality. Consequently
at most one sequence of the selected signs can give zero.
Its probability is at most $2^{-k}$ for every number $k$
of selected signs. Integrating over the other signs gives
probability zero. No independence of the four functionals
is used.

## 3. Putting the weight first

Here the order matters. A weight selected separately for
each target by avoiding its countable exceptional functionals
would give a weaker assertion. Use the displacement interval
$I$ and normalized Lebesgue measure there as in
[Fitted §1](../overlap_fitted_calibration_dec25.md).
Take the common depth subsequence of
[Target §1](../overlap_division_target_dec24.md)
before the displacement is fixed. As in its §2 take the
full-measure set on which every fixed period has a strictly
positive compensated limit and the period deficit has
finite lower limit. The exceptional sets for the finite
readings can already be removed simultaneously by
[Calibration §2](calibration.md) below. None uses a sign
in (1).

We give the measurability details without assuming a
measurable choice of an entire constructed theory. At
each depth form only the following **countable** table
on $I$. For every period and each of $b,bH_j,bR_j$
at both distances use
$$
        \frac{\bar c_2(0)}{b_+ b_-},\qquad
        \frac{\bar\tau_1(0)}{b_+ b_-}                               \tag{3}
$$
of Ward (4)–(5). The field factors $b_+,b_-$ are those
of Ward §3. They are unrelated to the bump $b$.
Use the unscaled linear weights, allowing signed values
in this table. The functions of the target are Borel:
at finite regulator the numerator comes from the actual
finite integrated coefficients, the nonzero vacuum and
the continuous bare fit, and the factors in the denominator
are nonzero entries on the invariant spinor lines of
the analytic singleton matrix. Their construction is the
one used in [Ward §1](ward.md). Values at any excluded
points can be assigned zero.

For precision, pass each real and imaginary component
through $v\mapsto v/(1+|v|)$. At step $j$ partition
the first $j$ transformed coordinates in $[-1,1]$
into dyadic boxes of side $2^{-j}$ with a fixed boundary
rule. Among the surviving depths choose the first
box in a fixed order containing infinitely many, and
retain just those depths. This choice is Borel in the
target: infinitely many is the intersection over integer
thresholds of unions of membership events above threshold.
Use the first retained index larger than the preceding
chosen index for the diagonal. All table coordinates
now converge in the compactified interval.

At each eligible target pass further to the massless
hierarchy subsequences of Ward §§3–6, including the
two current coefficients there. This step requires
only separated tests, and every further extraction
preserves the diagonal limits. The needed fixed-period
bounds hold on the initial sequence by the positive
compensated limits of Target §2. The further choices
use compactness as in
[Hierarchy §§1, 4](../overlap_antiperiodic_hierarchy_dec25.md)
and [Volume §4](../overlap_antiperiodic_volume_dec25.md).
For fixed $d$, (4)–(5) of Ward identify the table limits
with $C^d,H^d$ on its test entries. In particular those
limits are finite there. A cofinal choice of periods
has the nonvanishing property used in §2 by Ward §4,
including the relative-distance tests. No measurable
choice of that cofinal set is necessary.

To see this last point directly, invert the transformed
limits wherever finite and set the other values to zero.
For each period and each of its four tests form the
event that the resulting series in (1) is absolutely
convergent, has infinitely many nonzero coefficients,
and sums to zero including its constant. These conditions
are countable tests on Borel functions of the target
and the signs. Each section at a fixed target has sign
measure zero by the argument of §2, irrespective of
whether that period is eventually used. Tonelli applied
to the indicator of the countable union therefore shows
that almost every sign sequence works at almost every
eligible target. Fix one such sequence **once**, declare
(1) for B08.1, then select the target and the further
subsequences above. On the required tail every series
is the actual functional applied to (1), by continuity.
This proves the assertion in the stated order. The
declaration is existential. Neither a particular good
infinite sign sequence nor a numerical target was computed.
