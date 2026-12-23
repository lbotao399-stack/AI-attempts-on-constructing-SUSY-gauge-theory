# The original overlap breaking with arbitrary supercurrent and composite spectators

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E12 and E13 at D03 and
E07. Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December
2026 UTC. Use [the physical local products](overlap_local_products_dec23.md)
at **145aa173ab9d54e63265ae6dcc364629a48e8e8a** with their
given gauge law, terminal tests, six runs and $\beta^{-1/4}\le m\le1$.
Use [the entire breaking (1)](overlap_edge_defect_dec23.md),
including the convolution, all the differentiated half-overlap
terms and the positive-exponent cubic.

## 1. Finite prescription and locality

In the spectator product use [the slot prescription (2)](overlap_local_products_dec23.md)
with the following extra order everywhere. At
$j=3e+2z-4(t-1)\ge-1$ use the Taylor remainder through degree
$j+1$, and use identity for $j<-1$. This includes the ordinary
pair, $j=-1$. As before suppress all terms with internal loops
in the final matching. Every surviving nontrivial component
has at least two powers of $a$ by (4) there. For the ordinary
pair count one independent position, at most polynomially many
offsets and the two weights $a^{5/2}$, giving one power before
its constant jet. Thus this common choice has the same limits
as local products (3) and [the gluino shift](overlap_local_variation_dec23.md).
Use it also with a further current.

For the breaking append $a^{-1/2}B(x)/g$ in field order.
In all terms with **only spectator** operations retain the
exact insertion. In the additional corrections involving the
breaking use the polarity polynomial through $\lceil\beta^2\rceil$
terms in $D_m$ and the derivative of that polynomial in
$\mathcal X D_m$, as in [segments §1](overlap_edge_segments_dec23.md).
The original action, equation kernels, terminal multiplier and
defining denominator are unchanged. The force $E_\mu$ in (1)
of the breaking source remains the full logarithmic derivative.
After this convention apply these two rules.

1. Allow the slot matchings to include edges from a gluino in
   the breaking to another vertex. Never select an edge internal
   to the breaking. Such a pair in the final Gaussian expansion
   stays intact. In a component containing the breaking and at
   least one more vertex, count the breaking once in $t$, omit
   it from the singlet count $z$, count only intervertex edges
   in $e$ and use
   $$
                    j=3e+2z+3-4(t-1) .                            \tag{1}
   $$
   Apply the same degree rule as above, using $ax$ as its test
   variable, even for a nonlocal fermion slot. Use exactly the
   same subset sum as local products (2), on these allowed edges.
2. After the exact equation contacts use the triple operation
   of [breaking §2](overlap_edge_defect_dec23.md) with each
   eligible equation hit in the breaking. In addition to the
   explicit clovers, include the clover left at every fully
   hit decorated vertex. For such a vertex collapse its test
   coordinates with those of its assigned equations and apply
   the first Taylor jet in the resulting common variable by
   the chain rule. The operation leaves $ax$ fixed, moving
   the clover argument toward the site of the equation hit
   in the breaking. Require the original $\lceil\beta^7\rceil$
   distance to the anchor and the original common-cell
   $100\lceil\beta^{14}\rceil$ path condition. Subtract
   the sum of the single eligible triples, with **all**
   other permitted slot operations and the actual derivative
   signs. No two triples may use the same breaking.

There is no ordinary–clover operation. The triple never uses a
test variable of a nontrivial component, since the relevant
clover and its partners have no residual slots and the equation
at the breaking is a separate argument. The rule therefore
commutes with the component jets after fixing the equation
assignment. The finite inverse argument of local products §1
applies to adding overlapping edge sets. The new corrections
involve an edge incident on the breaking or a triple with a
breaking hit. Their physical ranges are at most
$Ca\beta^{14}$ at fixed degree, beyond any prescribed external
paths. They vanish on tests separated from the appended
argument. This includes the terms where a differentiated
kernel connects to a fermion away from $x$, by its polynomial
range in the added corrections.

## 2. Estimate in the common gauge measure

Let $k$ be the equation count, $Q$ the other gluino count in
the spectators and $d'$ the number of positions including
the breaking. Write $H_B$ for this prescribed reading with
terminal multiplier $h$. For $M=16d'+4Q+40$,
$$
 \boxed{\displaystyle
 |H_B|\le C\left(g\,\mathbf1_{\{k=Q+3\}}+a\beta^D\right)
                  \|h\|_\infty\|\Phi\|_{C^M}.}                    \tag{2}
$$
The proof uses the overlap law at the same mass throughout.

First expand the physical equation contacts exactly. In the
terms with only spectator operations the cost of using the
same polynomial for the breaking as in the corrections is
smaller than every power of $1/N$. At each placement the
error of a kernel or a marked kernel is at most
$C e^{-c\beta^2}$ by segments §1. The true inverse costs
at most $1/m$ and the local polynomial contractions cost
powers of $\beta$. The number of positions, including the
unrestricted nonlocal summation sites before truncation,
and all physical factors cost fixed powers of $N$. Use
[the logarithmic derivative moments (7)](overlap_exponential_collar_dec23.md)
for force factors. These estimates also allow the replacement
of every residual contraction by $P$ as in local products §2.
They apply with arbitrary bounded positional masks, including
all triple choices. In particular an equation assigned to
$D_m\lambda$ has its full kernel before this approximation.

Apply the matching identity of local products §2 with the
breaking-internal pair, if any, omitted from the subset sum.
All choices have identical triple operations. If the breaking
has $r$ intervertex edges and $q'$ assigned equations, then
$r+q'=1$ or $3$. Its weight with these assignments costs
$a^{-1/2+3q'/2}$ times powers of $\beta$. Its loss relative
to $a^{4-3r/2}$ is at most three powers, exactly the allowance
of (1). All the local slot offsets from $x$ cost powers of
$\beta$ by the marked kernel range. Thus a nontrivial component
containing the breaking has at least two powers of $a$ after
the Taylor remainder, by the same count as local products (4).
Every other nontrivial component has that gain as well.
Choose these locations first. Apply
[placements (1)](overlap_edge_placements_dec23.md) with the
fixed paths added to the grid sink and with the localized
coefficients of segments §1. This counts all other fully
hit vertices after the invariant rotations of local products
§2 and the explicit clovers. Triple choices cost a first
derivative on the independent arguments indicated above.

When the breaking has no intervertex edge, either $q'=1$
or $q'=3$. If there is any other nontrivial component, at
$q'=1$ count the marked equation as an extra moving endpoint
of weight $a$ instead of $a^2$. Its site fixes $x$ up to
polynomially many choices, and the possibly remaining internal
contraction costs only a power of $\beta$. Thus we lose only
one of the two gained powers. At $q'=3$ choose the anchor
independently with joint weight $a^4$ and use the three
fixed paths as additional sinks. There is no loss of a power.

Finally suppose every spectator gluino is hit and there is no
edge to the breaking. Regroup by the spectator assignments,
keeping the remaining $q'$ equation rows in order. No spectator
slot has been removed by the partial operations. Undo the
breaking approximation in the triple terms by the same
negligible error estimate and retain the full ordered kernel
and its derivative. The remaining sum is exactly the original
[breaking (3)](overlap_edge_defect_dec23.md) with $l=0$,
$k=q'$ and all the remaining clovers, including those produced
by the spectator hits. There are no ordinary pairs in that
reference sum. The spectator assignments carry a common sign
before permuting the remaining partners. The free $a^4$
sums have bounded total mass and the other positions were
identified by the actual contacts. The cited bound gives
$C a\beta^D$ for $q'=1$ and $C(g+a\beta^D)$ for $q'=3$.
This last use retains the summable derivative bound and the
projected clover moments of breaking §6; a polynomial loss
multiplying $g$ would not suffice.

The total Taylor remainder order is bounded by the sum of
the used $j+2$, with at most $(Q+3)/2$ intervertex edges,
at most $d'$ vertices and one triple derivative. The
zero-edge reduction uses the original derivative count on
a list no longer than the starting one. This proves (2)
in the indicated norm. No estimate at $m=0$ is obtained.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
