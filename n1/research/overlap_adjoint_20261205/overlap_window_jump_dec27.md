# One ordered sharp cut and its lower endpoint on logarithmic grids

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **3c224c115238f14636d60ee7cc8986a7efe54bb3**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Trace (1)–(3)](overlap_window_trace_dec27.md)
  **194a8009477707e10bdaa255c48da74022fa6f0c**.
* [Pairs (1)–(4) and §3](overlap_window_pairs_dec27.md)
  **db984a03581aa0f7313980b9e4791db7bda145ec**.
* [Decay (8)–(9)](overlap_window_decay_dec27.md)
  **2744ecf76ac37fc8f137dc6aca1c0f59a11a3952**.
* [Bands §§1–3](overlap_window_bands_dec25.md)
  **24801a6b77d501192ade4c287d3d185c4651a5b4**.
* [Births (1)–(5)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Fine measures §§1–2](overlap_charged_measures_dec25.md)
  **c95dc4d0c3ae2887d4650edd39ced0b3a5014bcc**.
* [Output density (1)–(3)](overlap_mixed_density_dec25.md)
  **d9614d156fe8705e2ec60d5159c7d216ebeb1789**.

## 1. Statement and the order of the limits

Use the same charged insertions, physical gap, $t,u\ge\epsilon N$,
period, orientation, common history and $q_N$ as in Trace.
Resolve one chosen line of the ordered determinant. Keep the
second line uncut. Write $\nu_N(w;h)$ for the resulting complex
measure on the observed history $A$, including the joint position
test $h$ and the filter $w(c/a)$ on that line. At zero use $w(0)$
in the undivided source. The notation also allows selection of
a particular invertible or singular contribution. All positions
in this note have fixed positive separation across the two marks.
Put
$$
  L_b(v)={\bf1}_{[0,b]}(v),\qquad
  S_b(v)=\chi(v/b),\qquad
  \chi=1\text{ on }[0,1],\quad \chi=0\text{ on }[2,\infty),
$$
where $\chi$ is smooth and real. Either convention at $b>0$ is
allowed for $L_b$. The high part is the exact complement.

**Theorem 2.** On one further cutoff selection the following
results hold for any countable list of the permitted level
sequences, fixed periods and observed levels.

1. For every fixed $b>0$ the sharp readings $\nu_N(L_b;h)$,
   their complements, singleton readings, interval readings,
   and the smooth readings have limits against **every** bounded
   Borel observation on $A$. Write $\nu$ for these limits.
   The uncut sum is the literal unfiltered pair and the high
   reading has variation at most $C_h/b$ on $A$. The positions
   include separated pairs of fixed coordinate boxes with
   arbitrary faces, smooth joint profiles away from the diagonal,
   and their products. One can include any countable list of
   factorized profiles of Trace §1, even changing with $N$,
   on fixed separated boxes. For changing profiles this assertion
   is about selection on the stated list.
2. The following estimate holds in **total variation on the
   history**, with bounds also before the cutoff limit,
   $$
       \int_{\mathbb R}
         \|\nu(L_{\exp z}-S_{\exp z};h)\|_{\rm TV}\,dz
                      \le C_{d,\epsilon,\Delta}\|h\|_\infty .      \tag{1}
   $$
   Here use one pair of separated boxes. For changing profiles
   use the supremum over $N$ on the right. In particular as
   $b\downarrow0$ the sharp reading has the smooth bottom limit
   in logarithmic mean on each fixed-ratio interval of thresholds
   against any bounded observation. For any countable list of
   ratios $\rho>1$ and almost every common $s_0\in\mathbb R$,
   the sharp readings along **every** sequence
   $b_j=\exp(s_0)\rho^{-j}$ on this list converge as $j\to\infty$
   to that same bottom. The exceptional set here can be taken
   independent of the history observation and of smooth joint
   profiles. For box cuts and changing profiles use a countable
   prescribed list in this simultaneous statement.
3. Use a countable list of the above probes in the fitted
   reference coordinates of Births, taking the limits of the
   bounded numerical changes as there. Both sharp assignments
   sum to the unfiltered reading. The common-birth reading in
   fixed reference coordinates has the original limit for the
   separated smooth tests. A surviving bottom, including the
   prescribed singular contribution, is allowed. The same
   conclusions apply to either choice of the ordered line.

For a single fixed box pair the assertion in part 2 holds with
that pair included in the list. The order is the cutoff limit at
fixed $b$, followed by the lower endpoint limit. At the upper
endpoint the bound of Trace permits $b\to\infty$ even with $N$.

## 2. Selecting the sharp cut

For each fixed profile in a countable list of Trace §1 use
the integrated measures on $A$ and the compactified height
$v=c/a\in[0,\infty]$ with mass $v T_c$ on positive heights.
On each draw first sum $T_c$ on the full height space, including
the position test. By Trace (1)–(3) these complex measures have
bounded variation. Their projections of the absolute majorants
on $A$ are dominated by the sequence at the end of Trace §3.
The unweighted zero strata are recorded separately by Pairs §3.

Select the weak limits of the positive height marginals using
$v |T_c|$, first for the countable profiles. Mark all atoms,
the ends, and a countable dense set in every such marginal.
On a countable generating algebra of the observed variables,
select the complex readings on the resulting countable interval
tests, including singletons at marked heights. An unmarked
boundary has arbitrarily small limsup strip mass. It follows
that every positive endpoint and both conventions are obtained.
For $v\ge b>0$ multiply by $1/v$ using uniform approximation
there, with value zero at infinity. Use the uncut reading minus
the complementary part to handle a test constant down to zero.

To pass to a bounded Borel observation, approximate it by
uniformly bounded simple functions of the generating algebra
in $L^1$ of the limiting positive control on $A$. Total variation
convergence of the majorants from Trace §3 and Pairs §3 controls
the error after taking limsup. This gives countably additive
limit measures on $A$ with the same domination at each fixed
cut. For an extra chosen sequence of bounded joint profiles in
Trace §1 take the uncut and smooth readings directly on a further
selection. They have the same positive control up to a constant
by Pairs (3)–(4) and Births (5). Their convergence at the smooth
lower endpoint follows by the Gram argument of Pairs §3. In
detail, the two arrays on the separated rectangles have bounded
mean squared norms. All pairings with the prescribed profile and
a fixed observation are bounded by the product of these norms
and the two suprema. Select the pairings on the countable dense
test family there. They extend to the limit Gram spaces by
continuity. The smooth low vectors are Cauchy there, and the
zero contribution stays constant.

Use rational separated boxes first. For sharp high tests the
cost of a changed position strip tends to zero with its width in
limsup by Trace §3 at each $b$. For the unfiltered and smooth
coefficients use the marking of the positive position marginals
in Pairs §3, including the singular terms, first on the countable
dense scalar filter family. Then use the uniform bounds on
filter differences there. This treats every fixed box with either
convention. For the joint smooth tests use a finite partition
into separated rectangles and the absolutely summable Fourier
expansion on the product torus. Each Fourier term is a product
with modulus one on the rectangle. For instance six derivatives
suffice for absolute summability in eight variables by
Cauchy–Schwarz and Parseval. This is a countable extension by
summable costs for each fixed $b$. The same extension works for
the smooth bottom since the $M$ bound in Bands (1) is uniform
in the scale of a single smooth transition.

## 3. Integrating the jump error before the cutoff limit

On an invertible draw put
$$
       Z_N(z)=\sum_{c>0}
        \big(L_{\exp z}(c/a)-S_{\exp z}(c/a)\big)T_c .
$$
For this step no Hilbert space factorization of the position
test is needed, only its supremum. We claim the pointwise bound
$$
        \int_{\mathbb R}|Z_N(z)|\,dz
             \le C_{\epsilon,\Delta,\chi}\|h\|_\infty Y              \tag{2}
$$
with $Y$ as in Trace (2). Choose any measurable $\alpha$ of
modulus at most one. Integrating the **same** phase on all
positions and heights gives the multiplier
$$
 \begin{aligned}
       w(v)&=\int_{\mathbb R}\alpha(z)
          \big({\bf1}_{\{\log v\le z\}}-\chi(v e^{-z})\big)\,dz,
             \qquad v>0,\qquad w(0)=0 .
 \end{aligned}
$$
The integrand is supported within $\log 2$ of $\log v$. The
function of $\log v$ in this convolution has bounded variation
before convolution, so $|w|$ and the Lipschitz constant of
$w(\exp s)$ in $s$ are bounded uniformly. Indeed the $L^1$
distance of two translates of the kernel is bounded by the total
variation times the displacement, by integration of its variation
measure. Either jump convention gives the same integral.

The commutator estimate of Pairs (2) holds with these two bounds
in place of smoothness. On the spectrum of $R=i q K$ the
scalar function is
$$
        g(x)=x\,w\!\left(\frac{q}{a\sqrt{x^2+q^2}}\right).
$$
It is locally absolutely continuous, and its derivative is
bounded almost everywhere by the sum of the two bounds. On
each open half axis this follows by the chain rule using the
factor $x^2/(x^2+q^2)$, and the bound extends through zero by
continuity. Thus the divided difference argument of Pairs (2)
applies on this draw even if the choice of $\alpha$ uses the
draw. Use Pairs (3) on this line, use it with the constant one
on the other line, and use Cauchy–Schwarz on the two terms of
Pairs (4) with the position supremum. This bounds
$|\int\alpha Z_N|$ by the right side of (2). Choose
$\alpha=\overline{Z_N}/|Z_N|$ where nonzero and zero elsewhere.
This proves (2). The singular coefficient contributes zero
to the difference, including configurations with index zero
and four kernel coordinates.

Taking the original expectation gives the finite-cutoff version
of (1) by Tonelli. In the limit, for each $z$ the variation on
$A$ is the supremum of sums over finite partitions of the
countable algebra because the measures are finite and the algebra
generates. This proves measurability using the selected pointwise
limits, and bounds the variation by the liminf of the variations.
Fatou proves (1). The same reasoning handles either convention
simultaneously, with separate bounds.

## 4. The lower endpoint

Write $D_h(z)$ for the nonnegative integrand of (1). For every
fixed $\ell>0$,
$$
        \int_{s-\ell}^{s} D_h(z)\,dz\longrightarrow0
                       \quad (s\to-\infty),\qquad
        \int_0^\ell\sum_{j\ge0}D_h(s-j\ell)\,ds
                              \le\int_{\mathbb R}D_h(z)\,dz .
$$
In the second formula take $\ell=\log\rho$ and include all
integer translates of the starting interval. The differences
along these sequences therefore tend to zero in variation for
almost every starting point. Add the smooth bottom limit, against
the prescribed bounded observation. The first formula proves
the asserted mean convergence in the same way. In particular
the mean of the *absolute* scalar error goes to zero for that
observation.

For simultaneity on smooth profiles fix rational separated
rectangles. Sum (1) over their Fourier tests with weights
$(1+|k|)^{-10}$, $k\in\mathbb Z^8$. This sum is finite. Outside
one null set of starting points the sum of the corresponding
weighted errors over all $j,k$ is finite. Each smooth profile
has Fourier coefficients bounded by a profile-dependent constant
times these weights. Use the countably many rational rectangles
and a smooth partition on any compact support off the diagonal.
This proves the assertion, also on finite sums with bounded
history coefficients.

An integrated bound need not prevent arbitrarily narrow
excursions on a prescribed sparse list of thresholds. This
argument leaves the unrestricted pointwise sharp lower limit
open. It does not resolve a jump on both lines at the same
height.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
