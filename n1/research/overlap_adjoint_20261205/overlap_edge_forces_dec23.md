# Bare action moments on physical overlap edges

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap E10.1 at C14 and D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the actual law, elementary rows, test, mass interval and lifts](overlap_edge_target_dec23.md),
[segments §§1–3](overlap_edge_segments_dec23.md)
and [placements (1)–(3)](overlap_edge_placements_dec23.md).
Write $K$ for the elementary tested insertion of placements §4
without a current or breaking. Put $L_i=L_{e_i}(v_i)$ for the
ordered lifts, allowing repetitions and distinct edges.
The observation $h(W)$ is external to $K$.

## 1. Leading moments

Use the matching of the $r$ labeled factors, with the empty
matching one and no perfect matching at odd degree. In the
**same thermal integral** as the spectator functional
$\mathcal J(\Phi)$ we obtain
$$
 \boxed{\begin{aligned}
 \Bigg|\left\langle h(W)K\prod_{i=1}^r L_i S\right\rangle_m
   &-\left(\int h\,dg\right)\mathcal J(\Phi)
     \sum_{\mathcal P\ {\rm perfect\ matchings}}
        \prod_{\{i,j\}\in\mathcal P}
              \frac{6\,\mathbf1_{e_i=e_j}(v_i,v_j)}{b g^2}
       \Bigg|\\
   &\le o((b g^2)^{-r/2})\|h\|_\infty\|\Phi\|_{C^M}.
 \end{aligned}}                                                     \tag{1}
$$
For either summand of (3) of the target independently at each
position, the uncombined bound is
$$
      C\beta^D b^{-\lceil r/2\rceil}
                        \|h\|_\infty\|\Phi\|_\infty .               \tag{2}
$$
The finite exponent in (2) can depend on the fixed degrees.
These are moments of the physical **action** derivatives with the
original Grassmann polynomials, not derivatives of their marginal
gauge density. We calculate the ordered Hessian and cancellation
[separately](overlap_edge_hessian_dec23.md).

## 2. The two action pieces

Choose the fine position of each force in its edge with weight
$1/b$. Keep the direction transported by its prefix.
The gauge term on bond $h'$ has all six contributions
$$
     \sum_{p\ni h'\ {\rm faces}}
          [\beta X_{h'}E_p-X_{h'}\log w(U_p)].
$$
It has moments of every fixed order bounded by a polynomial in
$\beta$ by [inverse margin (7)](overlap_exponential_collar_dec23.md).
The Majorana term on the same bond is
$-\lambda^T C(X_{h'}D_m)\lambda/2$, with the full overlap stencil
response. For fixed gluino positions use the contraction of
segments §1. Both fermion slots of a marked derivative are
localized within a polynomial radius of the bond to negligible
error by (1) there. Their absolute coefficient sum is bounded.

Evaluate all the equation pairs before local approximation.
Equations assigned to ordinary labels give the exact $a^4$
contact with canceled transports. An assignment to one of the
slots of a differentiated action instead fixes its equation site
at that slot. If $q$ equations hit $t$ force factors,
$t\le q$ and the extra factor is $C a^{3q/2}$, since no
independent sum of those sites remains. Use the full signed
matching with the remaining Majorana slots, or evaluate the
same identity via the left derivative on the ordered rows.
There are $p=l-k+q$ unassigned ordinary endpoints. Only
nonnegative counts contribute.

The $t$ touched force positions may be chosen with no saving.
Fix these positions and their local indices. Their assigned
equation paths end near grid bonds and hence serve as additional
known paths of length at most $4b$ in the sink count of
placements §1. This holds even if an equation site lies in a
different cell. The remaining $s=p+n$ free endpoints obey
placements (1) with the extra $a^{p/2}$, uniformly in these
data and independently of the other force positions. Other
force prefixes lie on grid lines, and only boundedly many
local neighborhoods must be excised from any selected segment.

## 3. Counting positions on each edge

Mark on every force edge the ends, the $t$ touched positions on
it and the ends of any initial grid runs of the already placed
paths. Include the projections of the local neighborhoods of
these fixed fields onto an edge when within distance $C\beta^6$
of it. Only boundedly many intervals of length $C\beta^6$ have
to be marked. All paths within a cell use grid bonds at most
on an initial straight run. Different positive grid edges
have disjoint bond lists and can approach within $C\beta^6$
only near their endpoints (unless identical).

On each edge cluster its remaining positions by successive gaps
at most $10 A$ with $A=\lceil\beta^{11}\rceil$. Clusters within
$10 A$ of a mark have polynomially many choices at fixed degrees.
Any other singleton gives negligible reading. Indeed use two
straight stretches of length $A$ in the gaps before and after
the singleton, between distances $2 A$ and $4 A$ from it.
All paths through the second include the first and none end
between the stretches except the singleton prefix. Apply
segments §3 to the two products. The product up to the selected
bond and the continued product after the second fresh factor are
independent Haar conditional on the remaining matrices. Every
continuing argument, including the observed terminal product,
depends only on the latter. The singleton direction is a
single adjoint of the former, with mean zero. No change to
the local coefficient at the selected bond is made.

Every unmarked remaining cluster has at least two members
and at most $b$ free choices times a polynomial in $\beta$.
Thus the force weights and assigned equations give the exponent
$$
   -r+t+\lfloor(r-t)/2\rfloor-3q/2
       =-\lceil(r-t)/2\rceil-3q/2 \ \le -\lceil r/2\rceil .
$$
This proves (2), including at odd order. At even order only
$q=p=0$, $k=l$, clover two-cycles and isolated unmarked force
pairs on the same edge can contribute to (1). One extra lost
power in any count absorbs any fixed polynomial in $\beta$.
In particular discard clover pairs near cell faces and pairs
whose $y,z$ coordinates approach those of another pair as in
placements §2. The force count is uniform under these exclusions.
We may also require force pairs to be more than $100(r+1)A$
apart and from all marks: the removed choices lose one free
position up to polynomial factors. Internal gaps of a pair
are at most $10A$.

## 4. Projection of the pairs

Use placements §2 on the clover pairs. They reduce to exact
site coincidences and invariant scalar dots. The time segments
used in their projection are far from the grid. All assigned
equations have canceled with ordinary partners. Choose free
segments in the gaps on the force edges including before the
first pair and after the last. Similarly choose one on every
other observed edge away from local terms. Replacing the
products by fresh Haar arguments makes all observed products
independent Haar and makes the prefixes up to the earlier
member of each pair independent Haar, also independent of the
observations. Indeed successive prefix products with fresh
Haar increments have this joint law even with arbitrary
interleaved fixed matrices. The common prefix of a pair
therefore disappears. The two bonds at $j\le k'$ on one edge
now contribute their direction dot times
$$
 \frac13\sum_{\substack{I=1,2,3\\{\rm orthonormal\ colors}}}
      X_{h_j}(T_I) S\,
      X_{h_{k'}}(\operatorname{Ad}_{U_{[j,k')}^{-1}}T_I) S ,
                                                                  \tag{3}
$$
where $U_{[j,k')}$ is the ordered product from $j$ through
$k'-1$, identity at equality. Here reassemble the **original**
two action derivatives, undoing all local approximations.
No independent Majorana or gauge expectation was taken in this
projection.

## 5. The Hessian on two fine bonds

In each (3) use Haar transposition on the later bond. Its
direction omits that bond. The weighted product of any fixed
number of log derivatives is smooth at zero extension, by
the exponential boundary law and derivative bounds of
[the angular formula (1)](overlap_collar_rotations_dec20.md).
The other factors are smooth there on the Wilson gap
neighborhood, and the Haar averages have already removed $h$.
Thus $\int e^{-S}(X S)Y=\int e^{-S}X Y$ for these ordered
products, with the same Berezin orientation. Other force pairs
and their relative paths are far from this bond. A derivative
on their gauge action marks, relative paths or interior clovers
is zero. A derivative on their nonlocal Majorana kernels,
including a kernel already differentiated in another pair,
is exponentially small by segments (1), since the two marks
are separated by at least $A$. Polynomially many local
neighborhoods or the full fine sums of fixed degree preserve
this negligible estimate. This justifies repeating the operation
on all pairs.

For $j<k'$ two different collinear bonds share no elementary
face. The gauge second derivative is zero. The ordered
Majorana derivative has absolute kernel sum at most
$C e^{-c(k'-j)}$ by segments (1). At equality
$T_I^2=-1/4$ in the fundamental, so the gauge part of the
projected second derivative on $h_j$ is exactly
$$
   \frac1{g^2}\sum_{p\ni h_j\ {\rm faces}}
                              \frac{\operatorname{Tr} U_p}{2}
     +\frac13\sum_{\substack{I=1,2,3\\{\rm orthonormal\ colors}}}
                                      X_{h_j}(T_I)^2 B_{h_j} ,     \tag{4}
$$
where $B_{h_j}$ is the sum of the six log losses of
[inverse margin §4](overlap_exponential_collar_dec23.md).
Indeed the second derivative of $\beta(1-\operatorname{Tr}U_p/2)$
is $\beta\operatorname{Tr}U_p/8$. The second contribution has
uniform moments by (7) there. The accompanying Majorana term
is the average of $-\lambda^T C X_{h_j}(T_I)^2D_m\lambda/2$
over the same three directions. Its kernel sum is bounded,
with the original sign. This includes all derivatives of the
overlap sign.

## 6. Summation

For each of the $r/2$ pairs take out $(b g^2)^{-1}$.
The remaining double sum has weight $g^2/b$.
Every term with $j<k'$ costs one summable exponential in the
lag and one factor $C g^2/m$ after that sum. Indeed each
Majorana Hessian supplies two rows, and any joint Wick matching
of $2u$ such rows costs $C_u m^{-u}$. This tends to zero per
marked pair, uniformly in the mass range. The same estimate
applies on the diagonal. Each convolution Hessian costs
$C g^2$ in every fixed $L^p$. The first sum in (4), multiplied
by $g^2$, differs from six by at most the sum of the six
deficits. Its difference tends to zero in every finite power,
uniformly by translations, the mean bound $C/\beta$ and
$0\le E_p\le2$. The mean bound follows from the all-mass
face estimate in [clovers §1 and §3](overlap_edge_clovers_dec23.md)
applied to the translated average in one fixed box.

These replacements are valid beside the full clover product.
For example sum the absolute clover pair factors with weights
$a^4$ over their support first, dropping positional restrictions
in an upper bound. Their product has bounded norms by clovers
§3. Apply Hölder with the small or bounded fine-bond errors
just proved. Other weights cost bounded quadratures.
On the surviving diagonal restore the separation and endpoint
exclusions and any exclusions involving a clover prefix or
another pair. The omitted fraction is at most $C\beta^D/b$
by §3, and even the crude fixed-position integrand of the
projected expression is bounded in mean by another polynomial.
Now each pair has exactly $b$ coincident positions. Distinct
surviving clusters have a unique matching, and the diagonal of
a pair occurs just once, with no order factor. The remaining
quadratures are exactly those of placements §4. This proves
(1), in particular the nonzero second moment $6/(b g^2)$ to
leading order on a repeated unit direction with no spectators.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
