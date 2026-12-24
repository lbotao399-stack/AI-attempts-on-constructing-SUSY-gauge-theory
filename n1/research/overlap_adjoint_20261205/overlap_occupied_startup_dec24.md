# Exact startup in the small reference cap on the full physical support

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap B08.5, C16–C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input [repair](overlap_occupied_repair_dec24.md) through
**92640e7dcc67f45b31e4aeccc1eb1da257e2cb26**.
Use [November (7.4), Lemma 16.1, (118.9)–(118.10)
and (119.4)–(119.5)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
with the one-site gauge and spin lattices of stationary §1.
In particular we retain the Wilson startup metric and classical
terms of Theorems 8.1 and 9.1.

## 1. The identity and the bounds

Write $U$ for the actual bare links, $U_*$ for the output of
repair §1, $P_*$ for its positive Wilson projection. At the
bare level $I_N=G_N=0$. Put
$$
 S_y=e^{(\log\log y)^2},\quad t=y^{-1/2} S_y,\quad
 b=\lceil(\log y)^2\rceil,\quad z=\beta+2\kappa .
$$
The symbol $\kappa$ is the slope in
[collar (16)](three_loop_step_and_collar_remainder.md).
Take $\tfrac12 y\le\operatorname{Re}z\le 2y$, $|z|\le 3y$.
The threshold and all selection tests are fixed while $z$
varies. Let $D$ be the sites on plaquettes with chord $>t$.
We use the open good tests off the threshold; the threshold
has Haar measure zero since each plaquette has a Haar marginal.
All statements below apply off those boundaries.
Choose the period at least $C_L b$ as required for the
Wilson hulls and the fixed repair windows, and $y$ sufficiently
large at fixed $L$, support exponent and letter weight $h$.

Let $S_N(U;z)$ denote the clipped gauge action of (7.4),
including its masked classical terms and zero initial loop row,
at coefficient $z$. For a regular exterior array $E$ use
$R$ for the sum of its entries with their good indicators.
For an exceptional array $K$ let $\mathcal P$ be the sum
over disjoint supports $X$ with nonempty assigned flag sets
$J\subseteq X$, carrying the product of the $K$ entries
and the open tests on $X\setminus J$, with union of the
$J$'s exactly $D$. Each $K$ is zero unless $J$ consists of
actual flags, tested on the included incident-plaquette
halo. The open tests on $X\setminus J$ are outside the
coefficient. This is the packing in (118.9). Evaluation
$E_{P_*}$ sends a particle and hole to the projected canonical
operators of [rotation §4](overlap_occupied_rotation_dec24.md).

For all sufficiently large $y$ there are such arrays giving
the following equality of **vectors**, at fixed repair tags:
$$
 \boxed{\displaystyle
 \left(\prod_{\substack{p\\\mathrm{plaquettes}}}
   \frac{W_\beta(U_p)}{e^\beta w(1)}\right)\Psi_{\Pi(U)}
      = e^{-S_N(U;z)} E_{P_*}(e^R\mathcal P)\Psi_{P_*}.}             \tag{1}
$$
At a zero of the gauge product the left side is defined as
zero, with no choice of physical sign at inadmissible links.
The original constant to restore is $(e^\beta w(1))^{6V}$
for $V$ sites. The additional probability variables integrate
to one. The identity keeps every saturated source since one
may apply any of [occupied words (1)–(4)](overlap_occupied_words_dec24.md)
on the left of the two kets. In particular source marks
are applied to the original word, with its contact.

In the two norms of (119.5), at any prescribed fixed support
exponent in place of one, the bounds are
$$
 \begin{aligned}
 \|E\|_{\rm root}
     &\le C(1+b)^C\{y t^5+y t^3 e^{-c b}+t^4\},\\
 \|K\|_{\rm hit}&\le C e^{-c S_y^2}.                                \tag{2}
 \end{aligned}
$$
Here regular entries are scalars with zero value and full
zero Hessian at identity. Both families are even. Every
term in $K$ has particle count minus hole count divisible
by four. The bounds include two slot moments and derivatives
through order six on good links with directions bounded by
$t(1+d(o,e))^2$ about the entry's anchor $o$. In $K$ hold
fixed all links meeting the $5b$-neighborhood of its
assigned set, the tags and the actual flag predicates.
Use the branch on which $X\setminus J$ is good. Away
from that branch the packing always multiplies by its
good indicator. The proof gives the same supremum bound
for the undifferentiated entries multiplied by their
predicates on arbitrary link arrays. The arrays are
holomorphic in the interior of the displayed $z$ domain
in these norms, at fixed period and tests.

Dividing the first bound by $t/\sqrt{y+\ell}$ with the
gauge comparison increment $\ell$ of screening §5, the
three contributions are bounded by a fixed polynomial
in $1+b$ times
$$
    C\{y^{-1/2}S_y^4 + y^{1/2}S_y^2 e^{-c b}+ y^{-1}S_y^3\}.
$$
All tend to zero, as does the second bound divided by
any fixed inverse power of $y$. This admits the actual
initial vector with arbitrarily small fixed fractions
of the subsequent input allowance.

## 2. Wilson rows and the extra plaquette factor

For clarity we use the stronger **pre-summation** estimates
of Lemma 16.1, pp. 190–193, rather than its final pure-gauge
regular cap. Its group is compact with simple nonabelian
Lie algebra, its representation faithful, and the price
here is exactly $r_p^2/2$ for $r_p=\|1-U_p\|$. Use the
same fixed $J,L$ history as stationary §1, zero initial
gauge loop, the direct coefficient $c_d$ and
$0<b_f<\min(1/8,c_d/16)$ of that lemma. Section 7.2
allows the present $b,t$ with comparison coupling
$y^{-1/2}$ and fixed comparability constants. The proof
uses finite derivative orders and fixed cover exponents,
which may be increased before taking $L$ large.

Here are the parts of that estimate used at complex $z$.
The row identity (16.2) has correction terms with at least
two actual plaquette chords, bounded with exponential
true lengths by (16.3). For a failed plaquette $r_p>t$
the price left after extracting the clipped base is
$r_p^2/2-b_f t r_p\ge 3r_p^2/8$. A good direct row
with failed relaxed selector has nonnegative remaining
price $(1-c_d)r_p^2/2$. With the positive exponent $R$
of (1), take the **negative** of the residual Wilson
actions in the exponent of (7.4), after the prescribed
classical subtractions. This applies to the regular
coefficients and the logarithms $F$ of their attachments.
The collar remainder below has positive sign. On a selected row (16.4) the
difference starts in degree three in link logarithms.
The correction paths and their derivatives retain at
least three factors of $t$, with the additional growth
along paths absorbed by the choice of the relaxation
length in that lemma.

On the good supports, (16.5) and the degree-four
conversion immediately after (16.5) give the rooted
regular bound
$$
                 C(1+b)^C |z|(t^5+t^3 e^{-c b}).
$$
In detail, one subtracts the prescribed initial cubic
and quartic rows with their own masks, keeps the long
paths at the exponential tail price, and uses the
summed translation cancellation through degree four
on the short lifted hulls. This is the (15.2) conversion
in the proof of Lemma 16.1. Its remainder has zero
constant and Hessian. The resulting regular and
indicator-difference terms before exponentiation are
linear in $z$. The failed supports contain a flag and
the absolute hit sum of the indicator-difference
terms at fixed exponent is at most
$C(1+b)^C |z|t^3$. These estimates use only $|z|$
in the Taylor factors and $\operatorname{Re}z$ in
the positive prices. This explains the continuation
of the estimates without moving a chart or a branch.

We record the derivative detail for those differences.
A difference of two good indicators is used on the old
good chart only, as on pp. 181–182. Its logarithmic
coordinates are bounded by $C(1+b)^C t$ there.
For the finitely many derivatives, each positive
derivative of an axial link logarithm in the stated
directions costs $C(1+b)^C t$ about its hull anchor
by differentiating the paths. A germ of order at
least three thus retains $t^3$ through order six by
the product rule or Taylor with remainder, using the
polynomial inverse chart widths there. For the long
row differences with active relaxed selector each
original chord is bounded by $t e^{d/r_{\rm sel}}$,
and a derivative of its vanishing matrix factor
costs at most $C t$ times a polynomial of path
length and distance from the anchor. The same
exponential reserve of (16.3) pays these factors.
If a relaxed test can fail or depend on a bad
plaquette, its center is within
$O_L(1+\log(2/t))$ of a flag. The entire nonautomatic
test neighborhood then lies within $5b$ of a flag
for large $y$. Everywhere else the selector is
constant on the good branch. Thus no derivative
of a sharp selector is used. Hard flag predicates
are the exterior tests in (118.9). Internal tests
of a good subset are fixed by the recorded flags.
The stated polynomial losses are permitted in the
indicator-difference estimate.

At every plaquette multiply the Wilson representation
at coefficient $z$ by
$$
       \frac{w(U_p)}{w(1)}\exp(\kappa r_p^2).
$$
On good plaquettes this is $\exp r(r_p^2)$ with
$r(0)=r'(0)=0$. At a good plaquette the first
derivative of $2-\operatorname{Tr}U_p$ costs
$C r_p t$ and its higher derivatives cost $C_j t^j$
for the bounded stencil directions, by differentiating the
link product and using tracelessness. Taylor's formula
gives $C t^4$ for the value and derivatives through
six of $r(r_p^2)$. It also gives zero Hessian at
identity. Assign this term with its four-vertex
mask, dividing the anchor weight equally. Where a
flag touches the plaquette retain the **whole** extra
factor instead in the flag component, without using
a logarithm there. Cauchy–Schwarz for the defining
convolution gives $0\le w(U)\le w(1)$.
There are at most $24m$ affected plaquettes for
$m$ flags, so this costs at most $e^{96\kappa m}$
using $r_p\le2$ and $\kappa\ge0$. Every zero of $w$
is included for small enough $t$.
This proves the regular bound in (2) and leaves a
fixed exponential cost per flag, with no division
by $w$ near its boundary.

## 3. Restoring the microscopic occupied state

Form the flag groups of Lemma 16.1 by overlapping
radius-$C b$ halos. Increase the fixed constant
to contain the repair window, a buffer for its
dependence range, every nonautomatic selector of
a failed row and the incident plaquettes. Include
the full halos and record all flags and choices.
A group with $m$ flags has at most $C(1+b)^4 m$
sites, with connected cover at most $C m$. Every
change from $U_*$ to $U$ is assigned to a group,
and changes from separate groups cannot occur on
the same plaquette. This follows from repair §1
since $t\le t_{\rm rep}$. Order the groups by
independent continuous site priorities using the
minimum in each group. Almost surely there is no
tie. Priority reads only involve the groups
actually used.

On positive bare support each hybrid field is
admitted: every plaquette comes from $U$ or $U_*$
and the latter lies strictly within positive support.
Use [regions (1)](overlap_occupied_regions_dec24.md)
at **this same level**, with column the identity,
both transfer projections $P_*$ and zero graph.
The common output vector is $\Psi_{P_*}$,
$\lambda=1$, $Y=0$, $M=P_*$ in rectangular (6).
The open kernels are $1-P_*$ and $P_*$. The changes
are those of rotation (2), with the last hybrid
equal to $U$. Evaluation of their combined symbol
on $\Psi_{P_*}$ is exactly $\Psi_{\Pi(U)}$.
No fine determinant is inverted. The internal and
open sums here need only be finite, independently
of the period, by the bare local extension in
rotation §2. Thus regions §§2–3 with empty incoming
list cost at most
$$
                      \exp(C_h(1+b)^4 m)                             \tag{3}
$$
per group, with the extra reads retained and with
an arbitrarily prescribed fixed cover exponent.
This includes any changes of rank. Canonical reductions
and pair contractions preserve the charge modulo four
of a connected component. On configurations where an
affected $w$ vanishes, the entire integrand vanishes.
For evaluating local coefficients there use the
bounded extension of rotation §2 even for the
intermediate fields. On the support that extension
equals the genuine sign. No projected-wedge identity
is invoked off the support.

For locality of the coefficients, every link read
records the whole repair window and every change
test. An edge with no marked plaquette in its
window uses its unchanged value on the good branch.
When a changed window from a different group is
read the supports meet and those groups are joined.
The order in a hybrid read is determined by the
priorities of those groups. In a coefficient with
assigned flags $J$ one can therefore perform precisely
these operations using $J$ alone and unchanged
edges outside the windows it selects. On the
complementary sites of the support the good indicator
enforces that choice. If a distant window has no
assigned flag its expression is the unchanged link,
also for purposes of differentiation. In particular
all discontinuous decisions are held fixed inside
the $5b$-neighborhood or enforced by the flag
predicates. Enlarge the recorded paths by the fixed
instruction range before overlap decisions, counting
its fixed multiple of the path length in the
exponential estimates. This proves a local extension
of each term and the common majorant used in (3).

## 4. Summing the groups at fixed tests

In the incident plaquettes of a group there are at
least $m/4$ failed ones. The two nonnegative-price
cases of §2 and the orientation average thus give
an exponent at most $-3 S_y^2 m/64$ in the absolute
value, since $\operatorname{Re} z\ge y/2$. Add (3)
and the collar cost. The number of possible connected
groups at a site grows at most as
$e^{C m(1+\log(1+b))}$ by a spanning walk with
steps bounded by $C b$. The cover costs also fit
in this estimate. Thus the per-site absolute sum
of decorated group weights is bounded by
$C e^{-c S_y^2}$ even if each group is multiplied
by $e^{c S_y^2}$ for sufficiently small fixed $c>0$.
This uses
$(1+\log y)^j/S_y^2\to0$ for every fixed $j$.

For each remaining scalar difference $F$ of §2
expand $e^F=1+(e^F-1)$. The hit sum is at most
$C(1+b)^C |z|t^3$ by the bound there, also after
six derivatives with fixed predicates. It tends
to zero faster than any inverse power of $1+b$.
Each nonzero selected difference sees at least
one flag in its support and consequently attaches
to a group. Merge overlaps, including all the
contraction and selection reads in §3. The
exponential divisor for repeated occurrences, or
the distinct-label restriction for the displayed
expansion, gives the rooted estimate of regions (5).
Every resulting component contains a multiplied
group. Remove at least one multiplier to obtain
the exceptional bound in (2). A fixed root change,
two slot moments and derivative directions referred
to the component anchor cost fixed powers of $1+b$
and its cover number as in regions §3, paid by spare
exponents. Take all the support reserves before
increasing $y$.

Conversely a disjoint packing with the flag tests
and recorded local conditions reconstructs these
components. Indeed a missing flag in any halo or
decorated support would have to be in another
member of the packing and violate disjointness.
A proposed split of one original group would have
overlapping initial halos. The remaining restrictions
are just the local validity checks in regions §3.
All resulting components are even and commute.
Assign equal shares to their possible anchors.
This proves (1) with (2) and no change of the
Haar measure. At fixed period the local series
converge normally on the parameter domain by the
same absolute bounds, giving the holomorphy claim.
The proof supplies the initial data, not the
integrated output at the next step.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
