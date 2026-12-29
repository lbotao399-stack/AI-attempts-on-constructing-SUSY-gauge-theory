# All ordinary source degrees from a short site estimate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U03, U08–U09 and U12.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

## 1. Claim

Work with the full ordinary list of
[AP Measured §1](../overlap_adjoint_20261205/overlap_ap_measured_dec25.md)
and [Stop](stop.md), before adding any birth or unit
contact. Use $\sqrt a\,v^T$ as the ordinary fine row.
Widths, budgets and deterministic spin and color profiles
are as there. Use the paths of
[Profiles (2)](../overlap_adjoint_20261205/overlap_division_profiles_dec24.md),
the fixed four-run and six-run alternatives, the
inclined rays and all sixteen local columns, with
separate fixed sums of costs. The signed estimates
below allow coordinate-monotone paths in the permitted
cells and lifts. Subsequent contact matrices use only
their own prescribed path types.

Write $k=|I|$ and $\varepsilon=10^{-9}$. For any fixed
$C'$ after delay,
$$
 e^{C'(1+x_t+w_0)V_t}[\,\|T^m_{I,t}\|\,]_m
        \le [C a^\varepsilon(1+k)^{9/10}]^k,\qquad k\ge1.          \tag{1}
$$
Here the inner brackets on the left denote integration.
All levels $0\le s\le t$ are permitted with their
corresponding output. The constant in (1) is independent
of degree, spacing and period after the onsets. The allowed
fixed budgets and families are kept throughout. Since
(1) is an integrated absolute bound, any multiplier bounded
by one can be inserted in a final reading. We use a
**signed** estimate first, with no such multiplier.

## 2. Counting restrictions which depend on another endpoint

We record a finite counting observation. Each path label
$i$ has one variable $z_i$ in a box of side $h_i$ in
fine units, weight $w_i(z_i)\ge0$ with
$\sum w_i^2\le1$, and an assigned path from a fixed
anchor to that endpoint. Allow each label one of the
following conditions.

* It must satisfy a restriction depending on a distinct
  label $j$, represented by a matrix $A_i(z_i,z_j)$
  of zeros and ones with column sums at most $B_i$.
* It is restricted to a fixed set of at most $B_i$
  sites. The unrestricted case takes the entire box.

Then the sum over tuples of $\prod_i w_i(z_i)$ times
all the indicators is bounded by $\prod_i\sqrt{B_i}$.
Indeed draw an arrow from $i$ to $j$ in the first
case. Sum vertices with no incoming arrow one at a
time by Cauchy–Schwarz, dropping their outgoing
restrictions after summation. Any remaining component
is a directed cycle of length at least two. Its sum
is the trace of the product of the rectangular matrices
$$
                   A_i(z_i,z_j) w_j(z_j).
$$
Each Hilbert–Schmidt norm is at most $\sqrt{B_i}$,
since the weight is on the **target**. Bound two
factors in Hilbert–Schmidt norm and all others in
operator norm. This proves the claim even for
two-cycles and unequal boxes. In particular one
need not lose a restriction on each cycle.

With $D_*,D_0,p$ as in [Sites](sites.md), the following
bounds apply uniformly with the other endpoint fixed.
A ball of radius $D_0$ has at most $C D_0^4$ sites.
An endpoint with a path of length at most $10D_*$
belongs to a ball of size $C D_*^4$. For an endpoint
within $10D_*$ of the other path use
$$
                            B_i\le C h_i D_*^3 .                   \tag{2}
$$
If $h_i<D_*$ use the box size. Otherwise take the
intersection of the other path with the box enlarged
by $10D_*$. On a single lift the portion in that box
has length at most $C h_i$ by monotonicity in every
coordinate. Cover it by at most $C h_i/D_*$ balls
of radius $C D_*$. The span bound on an inclined
ray or on a cell permits a fixed number of lifts.
This proves (2) with the original spin identifications.
These are counts of possible **endpoints**. They
do not assume uniform independent gauge transports.

## 3. The signed integral at lower degrees

Let $\kappa=10^{-7}$ and $1\le k\le2a^{-\kappa}$.
We show
$$
           |[\langle\xi_t,T^m_{I,t}\rangle]_m|
                              \le (C a^{1/100})^k .               \tag{3}
$$
First choose path or local types and split spin
coordinates. For the path labels choose one width
and root in the expansion of each tag. Keep the
whole contraction until integrating unmatched root
rotations as in [Combined §2](../overlap_adjoint_20261205/overlap_division_combined_dec25.md).
A root occurring only once gives zero. The complete-line
reading and the mass pairs are invariant. The local
rows are singlets and all other rotations cancel,
including at intersections with other paths. For
fixed widths the sum over the remaining root weights
is at most $k^k$ by Hölder on each class of equal
roots of size at least two, using the original
counting budgets. A fixed anchor uses just one
weight. The count of widths per row is polynomial in
$1+y$ at fixed period. At a fixed root the deterministic
endpoint weights before $\sqrt a$ have square sum
at most one up to fixed constants, by Profiles (2).
For rays and fixed-width alternatives use the same
bound after extracting a fixed data constant, with
$h_i\le C_d/a$. No sitewise bound on the sum over
different widths is imposed.

Expand these paths at their endpoints. For each tuple
of path endpoints put each path in the first applicable
class, with a fixed ordering for ties.

1. Its endpoint is within $D_0$ of a different path
   **endpoint**.
2. Its own path is at most $10D_*$ long.
3. Its endpoint is within $10D_*$ of another path.
4. None of these occurs.

In classes 1 and 3 record the other label as well.
Make no restriction using the summed local positions
yet. Centers of class 4 have disjoint balls of radius
$5D_*$ for sufficiently late cutoffs. Call them the
isolated centers. The following alternatives deal with
all possible local stencils.

**A free passage.** If some isolated center has no local
position in its $5D_*$ ball, expand all local slots
as well for these tuples. In the isolated path the
stretch from $D_*$ to $2D_*$ steps back from its endpoint
is at distance at least $D_*/4$ from that endpoint.
It misses the other paths and their endpoints, all
bounded local stencils and the other selected data.
The path traverses each selected bond once. Indeed it
is coordinate-monotone on a lift with the prescribed
span. The required separations and windows of
Sites §4 fit. The signed bound there gives $K_t a^{8k}$,
absorbing $\|\xi_t\|$ in $K_t$. The bounded local
multipliers and remaining path products depend only
on the complement of the selected bonds. Even the
unrestricted sum of absolute endpoint and local
prefactors is at most $[P a^{-3/2}]^k$ by counting
norms for paths and $P a^{5/2}$ per site on the local
rows. Take the first free center if several qualify.
All decisions are deterministic in the position tuple.
The price of these terms fits (3).

**All passages blocked.** For each isolated center choose
the first local label with position in its $5D_*$
ball. These labels are distinct. At fixed path endpoints
and fixed choices the local restrictions are rectangular.
In fact the chosen label must be in the indicated ball
and each earlier label must be outside it. Take the
intersection of these requirements separately on
each local label. This gives a disjoint partition
and does not bound a signed local sum by another
signed sum over a larger domain. Expand only the
chosen local labels, retaining the other restricted
local rows in the ket. Each chosen label costs at most
$P a^{5/2}D_*^4$ in absolute sum. All the bounded
gauge factors of expanded labels can now be taken
outside the ket norm.

Apply Sites (1) to the remaining local rows and to
the unscaled coordinates of **all** paths and chosen
local labels. Every endpoint of class 3 is farther
than $D_0$ from the other endpoints and at least
$D_0-5D_*\ge D_0/2$ from the chosen local positions.
It thus earns $D_0^{-p}$, even though other local
sums are still present. No site gain is needed
on the other labels. The estimate is uniform in
the retained restrictions and chosen positions.
We can now enlarge the remaining endpoint domain
to just the positive indicators in §2. Use class 1
with its ball indicator, class 2 with the fixed
short set, class 3 with the tube indicator (2)
and class 4 with the full box and one chosen
local cost. Include the factor $\sqrt a$ per path.
Apart from fixed polynomial losses, the prices are
$$
 \begin{array}{c|c|c}
 \text{class}&\text{price}&\text{upper bound}\\ \hline
 1&\sqrt a\,D_0^2&C a^{3/10}\\
 2&\sqrt a\,D_*^2&C a^{2/5}\\
 3&\sqrt a\, h_i^{1/2}D_*^{3/2}D_0^{-p}
                                   &C_d a^{p/10-3/40}\\
 4\text{ and one local}&
       \sqrt a\, h_i^2 a^{5/2}D_*^4 &C_d a^{4/5}\\
 \text{one remaining local}&a^{2/5}& a^{2/5}
 \end{array}                                                       \tag{4}
$$
For (4) only the bound $h_i\le C_d/a$ and the
finite counting observation are needed. In particular
$p/10-3/40>7/100$. Charging a class 4 pair as two
slots still leaves at least $7/100$ per slot.
The bound includes the case of no paths and also
the case of no local labels.

For clarity the remaining losses fit
$K_t[P(1+k)^8]^k$. The root partition uses $k^k$,
the classes with targets at most $(2k+2)^k$,
and the first local labels at most $(1+k)^k$.
Sites (1) costs at most $(1+k)^{2k}$ times the
polynomial. Spin, color, width and family choices
and local suprema are covered by $P^k$. The
positive margin $7/100-8\kappa>1/100$ absorbs
these losses and $K_t$ after delay. This proves (3).

## 4. From signed readings to absolute variation, and the tail

For $1\le k\le a^{-\kappa}$ use
[Source (5)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
Each nonempty reading on $A\subseteq I$ is exactly
the linear evaluation in (3) with $2|A|$ rows,
including their partners and order signs. Use
the integration of this **positive** reading.
For the empty reading use Stop (3). The two
complementary square roots and the $2^k$ choices
give (1), also with its extra exponential price.

For $k>a^{-\kappa}$ use the actual positive mass.
At fixed history every ordinary row has norm at most
$\sqrt a\,P$ by the square budgets, the logarithmic
width count, the local envelopes and bounded
transport. Each output row has norm at most
$\sqrt a\,E$ by [AP Raw (3)](../overlap_adjoint_20261205/overlap_ap_raw_dec25.md),
since $S_y(1+\log y)=y^{o(1)}$. On a list of $k$
ordinary and $j\le12V_t$ output rows the unscaled
coefficient is $p_m$ times a Pfaffian with operator
$K_m C^{-1}$, $\|K_m\|\le1/m$. For row matrix
$F$, take the determinant of $F K_m C^{-1}F^T$
and use the top exterior power on these $k+j$
arguments. The square root costs at most the product
of the row norms times $m^{-(k+j)/2}$. This also
holds for dependent rows and gives zero beyond
the dimension. The Hilbert sum and vacuum division
therefore cost at most
$$
             2^{6V_t}(P/\sqrt\rho)^k
                       (E/\sqrt\rho)^{12V_t}.                     \tag{5}
$$
Every such list has $\log(1+k)\ge\kappa\log(1/a)$.
The logarithm of the per-letter cost in (5) is
$o(\log(1/a))$ by Start (1), and
$12V_t=O_d(\sqrt{\log y})=o(k)$. As
$9\kappa/10>\varepsilon$, (5) gives (1), including
its extra price. This proof leaves the full
saturation polynomial in the low-degree estimate
and uses no inverse bound at zero mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
