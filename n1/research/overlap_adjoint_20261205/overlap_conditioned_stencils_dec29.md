# Concentrated singlet averages with several microscopic Ward insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap E12.2, E10.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
Input [e2fc2681774adf8dee2a0175cefb03b0f4b91b61](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic links, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center, zero angle, positive exponent and fixed
orientation. Retain every saturation and the original single signed
denominator. The estimates are conditional on the cited results
and their [November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, including §§7–16,
118–120 and 126. Use the same increasing schedule and its
almost-every-coupling and zero-energy selections. Take the cutoff
limit at each fixed selected period before the period limit.

* [Means (1)–(5)](overlap_shrinking_means_dec29.md)
  **3e3cf7065f4b697a8704ac3f0f717d492a8c4747**.
* [Local §§2, 4, 5](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Flags (2), (5)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Gauge §§1, 2, 4, 5](overlap_reconstruction_gauge_dec27.md)
  **fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a**.
* [Averages (1)–(4)](overlap_breaking_multiple_averages_dec28.md)
  **36f952f57394c70196c4a27ee3ffef969b4c123a**.
* [Integration §§1–4](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Contacts §1](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.

## 1. The growing list

Fix the physical period $d$ and sufficiently late retained level $t$.
Use $a=a_N$, $M=a_0/a$, $y=x_N$ and the normalization
$\mathcal Z^{-1}d\mu$ of Gauge. For an intermediate level $s$
the ratio $a_s/a$ is denoted $H_s$ in Gauge. We write the ratio
out below to keep $H_N$ for the lower cell side of Means (5).
At $t<s<N$, $a_s/a\ge M^{1/2}$ let $J$ be any ordered list of $k\le 2y^{1/20}$
centered coordinates at $s$. Use $T_{J,t}$ of Gauge §1 with all
output slots and the original unaveraged input at $s$.

For a fixed-stencil microscopic gauge singlet $H_v$ of Means,
including $F_p(v)\cdot F_{p'}(v)/(3g^2)$ with $g$ the bare coupling,
the dot given by the adjoint metric and $p,p'$ increasing planes,
take $U$ with deterministic complex weights $c_v$. Allow
a fixed power of $1+y$ in the stencil bound as in Means. Assume
$$
 U=\sum_{\substack{v\\\mathrm{fine\ sites}}}c_v H_v,\qquad
 \sum_{\substack{v\\\mathrm{fine\ sites}}}|c_v|\le p_0,\qquad
 \max_v |c_v|\le p_0/u^4,\qquad
 u\ge H_N=\left\lceil e^{\sqrt y}(1+Q_N)^2\right\rceil .
$$
Here $p_0\ge0$ is a numerical budget and $Q_N$ is the common
one-step bound of Means. For a clover pair on the intersection of two normalized cells $u$ is the smaller
side in bonds and $p_0$ is the square of the smaller to larger
side ratio. The mean $m=\mathbb E_0 U$ uses the original vacuum.
Then
$$
 \mathcal Z^{-1}\int |U-m|\,\|T_{J,t}\|\,d\mu
              \le C_{t,d}\,p_0 e^{-\sqrt y/2}.                    \tag{1}
$$
The estimate is uniform under multiplication of $c_v$ by any
deterministic indicator, centering the resulting sum anew.

For $p_0=0$ this is immediate. Divide by $p_0$ otherwise.
Use the two square-zero labels of Means §2 for the normalized
sum and its conjugate, with their mean subtractions outside the
connected expansion. Stop at the first $r$ from $N$ with
$a_r/a\ge M^{1/5}$. Gauge §4 gives
$M^{1/5}\le a_r/a\le M^{1/4}$ and $s<r$. No slots in $J$ have
yet been inserted. Write $Q=Q_N$. By Means (2)–(3), in the
total cost at cover exponent two of Flags §1, the two singleton
increments and their two accumulated scalar differences each
cost at most
$$
 C_{t,d} Q(a_r/a)^{-14/5}\le C_{t,d} Q M^{-14/25}.
$$
Indeed the singleton increment bound is the distinguished
sum in Means (3). The difference of its accumulated scalar from
its final vacuum mean is obtained by continuing just that label
to $t$ and reading the empty coordinate. The remaining scalar
sum is geometric by Local §2, and the final remainder is
bounded by the same total. These computations occur before
any other insertion. They use the actual vacuum division.

The mixed increment and its full accumulated mixed scalar
are bounded by $C Q^3/u^4$. In detail the linear increment at
a step of ratio $L$ costs at most $\tfrac12 L^{-14/5}$
of the previous mixed total. A join costs at most
$Q/(2L^{8/5})$ times the product of the singleton total and
the other singleton cost per anchor. At input ratio $a_{l+1}/a$
the latter product is at most $Q^2 u^{-4}(a_{l+1}/a)^{-8/5}$
by Means (3). This proves the bound
$Q^3u^{-4}(a_l/a)^{-8/5}$ for the new mixed total, including
the new scalar. Sum over $l$ using $L\ge3$. This argument
uses a joint held density even on intersecting stencils.
It requires only the fixed two moments and six derivatives of
Local and Flags. There is no uniform-in-order use of Local.

Give **each** of the two variables radius $e^{\sqrt y}$ at
$r$, on the remaining increments and on the already accumulated
centered scalar exponent. The resulting cost is at most
$$
 C_{t,d}\left(e^{\sqrt y}Q M^{-14/25}
        + e^{2\sqrt y}Q^3/u^4\right)
 \le C_{t,d}\left(e^{\sqrt y}Q M^{-14/25}
        +e^{-2\sqrt y}\right)\le y^{-6}                           \tag{2}
$$
eventually, since $\log Q=o(\log M)$ and
$y=x+11\log M/(3\pi^2)$. Products of singleton terms still
use the original packing. In particular subtracting a numerical
mean changes no increment test.

Use Flags (5) without inspections down to $s$. At $s$ take a
prescribed sublist of $J$ with its partners in the nonnegative
complete-line reading $P_t$ of Gauge §4. Sum colors there on
the whole pair when necessary. Give each of these variables
radius $y^{-8}$. In Gauge §2 the older total required at this
step is small enough for the rooted sum. Explicitly (2) and
the contraction $1/16$ leave at most $y^{-6}$ in old increments.
The new hits cost at most $C k y\,y^{-8}$, by the paired
slot and step bounds there. Every sum of two or more hits
has ratio at most $1/2$ by the same argument, including an
old root, and the new total is at most $y^{-4}$. Continue by
Flags (5). Undoing the two large radii and the paired radii at
restoration gives
$$
 \mathcal Z^{-1}\int |U-m|^2 P_t\,d\mu
   \le C_{t,d}\exp\{-2\sqrt y+C(1+k)\log y\}
$$
in the normalized case. The color enlargement is made before
estimating this nonnegative square. Apply the complementary
readings of Gauge §5, Cauchy–Schwarz and the unweighted
estimate of Gauge §2 on the other factor. The $2^k$ choices
and the remaining exponential cost at most
$\exp(C'(1+k)\log y)$, which is below $e^{\sqrt y/2}$ eventually.
This proves (1) after restoring $p_0$. With no ordered list the
same argument uses the empty reading.

## 2. Several separated rows

Keep the actual separated list of Integration §1 and the current
variants of [Contacts §1](overlap_breaking_multiple_contacts_dec28.md).
Write $\nu$ for its full centered output on the retained history.
In Averages (1)–(2) also allow any fixed number of the new sums
of §1 in the small factors $E_<$. Evaluate their means in $\bar E_<$
one by one. Denote by $p_i$ their respective numerical budgets.
Then both inequalities hold with right side
$$
 C_{t,d}\exp(-c y^{1/40})
              \prod_{\substack{i\\\mathrm{new\ factors}}}p_i .   \tag{3}
$$
The remaining gauge factors can include those already allowed
by Averages, including the large ones with $E_\ge$ inside the
Haar integral. All mean replacements are on the same histories.

By multilinearity use $p_i=1$. A factor left at fixed positions
has polynomial bound and an absolute weight sum at most one.
Its stencil has fixed diameter. In the proof of Averages (3)
pull back the remaining slots of a low-degree action to the
finest level $l$ used there, $a_0/a_l\le \exp(y^{1/20})$.
Thus $a_l/a\ge M^{1/2}$ eventually. The cost of summing
the coordinates and ordered deletions is bounded there by
$\exp(C y^{1/10})$. Apply (1) to the remaining centered columns
on the original histories, including their ordered adjoints.
This gives
$$
 C_{t,d}\exp(C y^{1/10}-\sqrt y/2)
             \le C'_{t,d}\exp(-c' y^{1/5}\log y)                  \tag{4}
$$
also on the empty list. In particular (4) is available *before*
taking a modulus in the sum over the sites of the new average.

For precision about that order, telescope one small factor
at a time. For an old small factor use Averages §3 with the
new stencils at fixed positions. For a new factor keep the
other stencils fixed, split its sites into the disjoint row
neighborhoods and their complement of Averages §3, and use
the threshold $\exp(y^{1/40})$ on the possible near row,
$\exp(y^{1/100})$ elsewhere. As in Integration (2), a later
first eligibility or no eligibility on the near row leaves
only polynomially many first sites at its level, **for each**
site of the average. Here sum the absolute weights after the
estimate uniform in that site. The first site count of every
other row together costs at most $\exp(C y^{1/100})$ times
a polynomial. The decay $\exp(-9y^{1/40}/10)$ on the near
row suffices.

In the remaining cases keep the first sites fixed. All
restrictions on the averaged site are now deterministic
indicators of eligibility, applied also to its site mean.
The singleton inspection and regular coefficients of
Integration §3 are independent of the remaining summation
index. Thus the centered sum can be taken before absolute
values. For a degree above $y^{1/20}$ or an action at
$a_0/a_s>\exp(y^{1/20})$, use the bounded multiplier estimates
of Averages §3 with only the absolute weight sum and polynomial
stencil loss. The reserve $\exp(-c y^{1/20})$ absorbs the first
site count $\exp(4 y^{1/40}+C y^{1/100})$ and those polynomials.
Otherwise take the geometric mean of (4) and Cuts (4).
The remaining per-action power is
$(a_0/a_s)^{1/2-7/10}=(a_0/a_s)^{-1/5}$ as in Averages.
The descendant sums and first site count therefore give (3).
For no rows apply (1) directly.

Finally restore the common graph by Averages §4. At fixed
positions the new stencils are bounded singlet windows and
their number is fixed. Avoid them in each bond selection,
and sum their absolute weights only on the resulting error.
The gauge rotations fix the prescribed retained vertices.
This gives the same graph factor and preserves (3).
No pointwise density comparison with the unmarked vacuum is
used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
