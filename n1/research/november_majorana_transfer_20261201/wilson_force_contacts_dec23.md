# The leading gauge-equation contacts on physical Wilson edges

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D02 and E10. Human operator Li Botao. OpenAI Codex
GPT-6 /root, 23 December 2026 UTC.
Use [the full signed family](wilson_force_target_dec23.md),
the [line estimates (1)–(3)](wilson_force_lines_dec23.md)
and [the marked pair estimates (1)–(3)](wilson_force_marks_dec23.md).
Here $H_r$ always uses **both** pieces of each $L_{e_i}(v_i)S$.
Use the original unmodified action derivatives. In particular
there is no quadratic subtraction on the force factors.

## 1. Result

For $r$ labeled forces let the sum below run over
all their unordered perfect matchings $M$. It is zero
at odd order, and the empty matching contributes one.
Use the adjoint metric $(v,w)=-2\operatorname{tr}_{\mathbf2}(vw)$,
and let $\mathbf1_{e_i=e_j}$ test equality of the positive
terminal edges. With the precise six-clover and equation
pair tensor $\mathcal J$ of [cells §1](wilson_magnetic_cells_dec23.md)
we obtain
$$
 \boxed{\displaystyle
 \mathcal A_s\left(
 H_r-\mathcal J(\Phi)
       \sum_{\substack{M\\\text{force matchings}}}
       \prod_{\{i,j\}\in M}
         \frac{6\,\mathbf1_{e_i=e_j}(v_i,v_j)}{b g^2}
             \right)
 \le o\big((b g^2)^{-r/2}\big)\mathcal T(\Phi) .}                    \tag{1}
$$
The same formula holds with $H_r$ replaced by the ratio
$H_r/H_\emptyset$ using the original terminal vacuum density.
Here $H_\emptyset$ has no marks of any kind. The estimates
are uniform in the mass, periods and observations specified
in the target. At $r=2$ with no other tags and one real
unit direction on the same edge this determines the
leading signed second moment to be $6/(b g^2)$.
It is a statement about integrated moments with the
original Grassmann variables. No positive law for an
action derivative before integration is used.

Weighting the individual bond summands of a force by
a fixed continuous scalar function $f_i((j_i-1)/b)$
also works. In this case multiply each entry inside
the product in (1) by
$\int_0^1 f_i(u) f_j(u)\,du$. No complex conjugation
is taken in the bilinear moment.

## 2. Separating the two types of pairs

The odd case follows from lines (1) since any fixed
power of $\beta$ is dominated by $b^{1/2}$.
Set $r=2m'$ for the rest. Use lines §4, including
its negligible nonconstant Fourier coefficients.
All the equations must be paired with ordinary
fields, and $k=l$. In the remaining distribution the
equation contacts are independent of the links.
Their factor for a pairing $\pi$ is
$(-1)^{k(k-1)/2}\operatorname{sgn}(\pi)$ times the
products of the mixed $C^{-1}$ entries, the inverse
color metric entries and $a^4$ per identified site.
In particular the leftover force polynomials can be
reassembled **before** using gauge integration by
parts. The terms that paired a force row with an
equation have already been estimated in lines (3).
They were retained in the exact fixed-link formula.

Keep $B=\lceil\beta^5\rceil$. At leading order the
clovers lie on two-cycles in the free-endpoint count.
Two sites on such a cycle have maximum distance
at most $2B$ since the arrows bound the coordinates
in both directions. They lie in the same cell after
the face exclusions. If two distinct cycles have
even one common spatial site, three free coordinate
choices are lost, up to powers of $B$. Discard these
placements with the bound of lines §4. We can
also exclude any placements in which two different
cycles approach within $20B$ in all coordinates
by losing a whole free site. Thus there is a unique
possible pairing of the surviving clover occurrences.
A choice of arrows has been used only for bounds,
without any multiplication of a surviving term.

Each surviving clover is far from the initial time
and spatial faces. Its long vertical path is on
an interior spatial site. Below the earliest
occurrence on that line take a vertical segment
of length $B$ at least four bonds from the
occurrence, avoiding all local leaves. This is
possible by using a fixed multiple of $B$ below
that occurrence and the face margin in lines §4.
The segment meets no grid line, nor any spatial
prefix on the initial slice, and all carriers using
it use it whole. Use the independent Haar replacement
of [strips §2](wilson_cell_strips_dec22.md). A single
clover on such a line vanishes under this rotation.
Two on the same vertical line give the inverse
color metric in the two requested components times
the dot of the relatively transported clovers
divided by three. This removes **all** their
common prefix, including its grid bonds. The
relative product is vertical between the two
times. The discarded errors, even at the stated
scale in (1), tend to zero after all site counts.
Indeed only fixed representations occur and the
segment cost is $C\beta^D e^{-c B/\beta}$.

On each force edge the positions now form isolated
pairs of distance at most $10B$. Choose one whole
segment of length $B$ in each long gap before a pair,
including the gap from the corner to the first pair.
All local force and clover factors avoid the segments.
The prefix product up to the earlier bond of each
pair is independent Haar after replacement, conditional
on the other original link arguments. This follows
by successive Haar multiplication along the edge
as in [rotations (5)](wilson_cell_rotation_dec22.md).
A rotation at one pair multiplies both color vectors
there, regardless of the ordering of its labels.
Thus a pair with earlier and later indices $j\le k'$
on the same $e$ gives $(v_i,v_{i'})$ times
$$
  \frac13 \sum_{\substack{A=1,2,3\\
                     \text{orthonormal color directions}}}
        X_{h_j}(T_A)S\,
        X_{h_{k'}}(\operatorname{Ad}_{U_{[j,k')}^{-1}}T_A)S .
                                                                    \tag{2}
$$
Here $T_A=-\mathrm i\sigma_A/2$ in the original
Wilson convention, with Pauli matrices $\sigma_A$.
The product $U_{[j,k')}$ uses bonds $j$ through $k'-1$,
and is identity for $j=k'$. The factor $1/3$ and
the explicit sum in (2) are the orthogonal
projection onto the invariant two-color tensor.
The common-prefix removal is an equality in the
inserted polynomial after Haar averaging, with the
original Wilson measure left untouched. In particular
the $S$ derivatives in (2) are on the original local
action.

## 3. The same fine bond is necessary

For any polynomial factor $K$ and a direction $w$
independent of the differentiated link, Haar
invariance gives, with no division at a configuration,
$$
       \int e^{-S}(X_h(w)S)K
                 =\int e^{-S} X_h(w)K .                             \tag{3}
$$
Use this on the later bond $h_{k'}$ of (2). The
relative direction omits it. All other pairs use
disjoint short supports, since different grid lines
can meet only at their ends, the force clusters
are separated, and the vertical clover products
are in the interior. The earlier bond in (2), if
distinct, has no hop or incident plaquette involving
the later collinear bond. Indeed two parallel edges
on a unit plaquette are transversely displaced.
Consequently the term is **zero** for $j<k'$,
including $k'=j+1$. This uses the sum of the two
pieces of the later force.

For $j=k'$ the replacement in (3) is a Hessian.
Let $D_{W,h}$ denote the two hopping terms supported
on this positive bond, with their original spin
matrices, signs and link representations, excluding
the on-site part. For $p\ni h$ let $U_p$ use the
orientation of the gauge action. The result is
$$
 \begin{aligned}
 \frac13 \sum_{\substack{A=1,2,3\\
                     \text{orthonormal color directions}}}
             X_h(T_A)^2 S
    &=\frac1{g^2}\sum_{\substack{p\ni h\\\text{plaquettes}}}
                   \frac{\operatorname{tr}_{\mathbf2}U_p}{2}
                         -\frac13\lambda^T C D_{W,h}\lambda .
 \end{aligned}                                                       \tag{4}
$$
In fact $T_A^2=-1/4$ in the fundamental, so on either
orientation the second derivative of
$2(2-\operatorname{tr}_{\mathbf2} U_p)$ is
$\operatorname{tr}_{\mathbf2} U_p/2$. On the adjoint
the sum of the three squared infinitesimal rotations
is $-2$ times identity. The same value applies on
the inverse hop. Multiplying by $1/3$ and the original
fermion action factor $1/2$ gives the displayed
minus sign. There are $2(4-1)=6$ plaquettes per
positive bond. Iterate (3) on the other pairs since
the new marks are still local to their own bonds.

## 4. Summing the remaining positions

Each force pair now contributes $b^{-2}$, a sum
over one index on the common edge, and (4).
Factor out $(bg^2)^{-1}$ per pair. The remaining
index sum has weight $1/b$ and each mark is either
a normalized plaquette trace or a bounded local
bilinear with coefficient $-g^2/3$.
Retain the dot factors and all profile weights.

Here are the details allowing unrestricted position
sums at this stage.

* Relax the separation and endpoint restrictions
  on the force pair positions after the replacement
  by (4). At worst $O(B/b)$ of the choices were
  excluded, with a constant depending on the orders.
  The same applies to the force centers excluded
  by the clover prefixes, at fixed clover positions.
  The crude estimate of strips (1) with no selected
  segment costs only a fixed power of $\beta$ after
  summing the other close pairs, since the clover
  lags are bounded by $2B$. The positions that are
  restored are values of the local expression (4).
  No use of (3) on a collision of different clusters
  is needed.
* For the clover pairs exclude starts within $2B$
  of a boundary of a time interval of $d$ steps.
  The error is bounded by $C\beta^D/d$ after using
  the close-lag count. Move both time arguments
  of the test to the interval start at cost
  $C\beta^D d\,\mathcal T(\Phi)/b$. The omitted
  seminorm in the first bound is $\|\Phi\|_\infty$.
  Both errors vanish. Restore the complete ordered
  time square in each interval. For the original
  short lags the boundary exclusions within the
  interval cost $C\beta^D/d$. For a longer lag on
  a separate vertical line a straight part of the
  relative adjoint transport of length at least
  $c B$ avoids every local leaf. Its nontrivial
  entry gives exponential suppression by strips (1).
  For definiteness take the split at $2B$. For
  lags up to $2B$ at the same spatial site the
  two directed arrows really are allowed, since
  the two endpoints are within $2B$ of one another.
* In the restored squares the loss per pair from
  absolute counting is at most $C\beta d$. Thus
  all excluded near-face positions, repeated spatial
  lines and approaches of distinct clover pairs
  can be restored with error bounded by
  $C\beta^D d^{n/2}/b$ times $\|\Phi\|_\infty$,
  which tends to zero. This also covers positions
  within a fixed number of steps of the additional
  plaquettes or hopping terms. One may first restore
  the far and distinct lines and then the exceptional
  positions by this count. The argument is applied
  for each fixed matching. A well-separated short
  placement already represented has just that
  matching, including an equal-time pair.

With the force indices fixed we now have the
[marked pair lemma (1)–(2)](wilson_force_marks_dec23.md).
Every term with a fermion Hessian is $O(g^2)$
in the remaining reading, by its (1). Each product
of normalized plaquette traces gives precisely
the same limiting paired scalar by its (2). Thus
each Hessian contributes six in these units. Uniform
control by the original joint test seminorm follows
by [cells §4](wilson_magnetic_cells_dec23.md):
expand the test on a larger box with smooth
product cutoffs. The Fourier tail on the unit ball
of $\mathcal T$ is summable uniformly by the
product of the four-dimensional weights
$(1+c|\nu|^2)^{-4}$, one per test argument.
The marked bound uses only the suprema at each
frequency. On each retained mode the time weights
are smooth and the spatial weights bounded. Apply
the marked limit, then the quadratures with meshes
$a,ad$ for the clover pairs and $a$ for the mixed
equation contacts. These are exactly $\mathcal J$.
The independent weight $1/b$ on each force pair
gives one, or the asserted bilinear profile integral
by a Riemann sum. This proves (1).

Finally $\mathcal A_s(H_\emptyset-1)$ is smaller
than every inverse power of $N$ by
[density §4](wilson_magnetic_density_dec23.md).
Its Neumann inverse in the same algebra has norm
at most two eventually. This gives the ratio claim.

The result treats arbitrary fixed powers of the action
variation on the stated physical edges. It supplies
neither the local continuum gauge equation tested
against every spacetime composite nor an identification
of a separated interacting hierarchy. In particular
the mass condition is unchanged.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
