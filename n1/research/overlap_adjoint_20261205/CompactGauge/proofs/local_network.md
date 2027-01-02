# Separating a short measured network from the physical labels

## Comparison on short walks with a physical gap

Use [the two lengths](intervals.md), $M=H_N$, $y=x_N$.
After the indicated long integrations suppose the remaining
measured matrices in the physical integral are supported
on $p\le C(1+\log y)^C$ short walks with total length
at most $C y^{4/3}(1+\log y)^C$. Each individual
connected component has polynomial diameter in fine
units. They have the fixed positive physical gap from
all physical arguments. There are no free microscopic
slots. Allow a product of bounded functions, one per
walk or per intersecting component, with fixed-dimensional
external indices. For the matrix products below, splitting
them into entries costs at most $\exp(C(1+\log y)^C)$.
The full variation differs from the unmeasured physical
vector times the numerical reference moment by at most
$C M^{-1/6}$. For this statement compute the moment
separately on the following groups: join walks at
fine distance $\le M^{1/2}$, take transitive closure,
and evaluate each group on the simply connected
unmarked vacuum in its local frame at the **same**
cutoff and side, with all its actual links. Use the
joint reference when the group includes several copies.
There is no positivity assumption on the physical vector.

Here is a proof. First average rotations off the embedded
$s_0$ sites as in [the window comparison](release.md).
The only remaining measured factors are the short
ones. Independent Haar integrations already taken out
are parameters, on which a remaining test of the output
can depend arbitrarily. Intersecting short walks can
be treated in one connected component. Within a component
use a common argument. A site left fixed is an actual
root on every finer level. Use the [one-root estimate](network.md)
on a short entry, with fixed derivative orders six and
moments two. In particular a linear gauge differential
at that root may be nonzero. After removing the flat
value with its mask correction, the linear total-root
estimate is $C_j/L\le L^{-2/3}/2$. If two distinct
retained sites occur in a term, do not remove a
constant. Use its long cover with both reads.

For the first $O(\log y)$ steps use the smaller
$\lambda_l$ of [the individual proof](individual.md)
on entries carrying short labels. For a product give
each connected input a separate small radius. The
log of the inverse radius can be taken to be
$$
       C'_j y^{14/15}(1+\log y)^C+C(1+\log y)^C .
$$
Indeed the total initial cover is bounded by
$C'_j(1+y^{4/3})(1+\log y)^C$ by cutting walks,
and the held first integration uses the same six
derivatives at fixed window arguments. The real
marginal and mask sums in that calculation use
only the unmarked hit $y^{-1/2+1/40}$ plus the
total extra marked hit. Increase the displayed
constants to keep that hit below $y^{-2}$ at
every one of these first steps, paying polynomial
cost per step. For a join the projected cover is
at most the sum of the projected covers, with
one fixed enlargement per join already allowed
in the rooted estimate. The smaller exponent
therefore works also with several labels. Leave
the unmarked estimates at their original exponents.
The product of all inverse radii, even including
the stated number of components, is $M^\epsilon$
or less eventually, for every $\epsilon>0$.

Take $u_0$ the first level with $H_{u_0}\ge
\exp(y^{1/3})$. Use this symbol only for the level
in this argument. Down to $u_0$ the fixed-site
separation in level units is at least
$H_{u_0}/H_{s_0}$. Thus the preceding one-root
argument is applicable at every short extraction.
Use the ordinary cover after the initial steps,
paying the extra marked hits by the total small
norm as in [the short network](network.md). On
the pure measured calculation this gives at $u_0$
$$
 \text{surviving total}\ \le C_\epsilon M^\epsilon
                          M_{u_0,N}^{-2/3},
 \qquad
 \text{emitted exponential}\ \le C_\epsilon M^\epsilon .
                                                                    \tag{1}
$$
The latter is a sum norm of coefficients after
restoring radii. Before doing so the total of
new scalars is a convergent geometric sum. These
are estimates with at most $p$ labeled occurrences,
even when roots and endpoints coincide.

One must still show that (1) can be used with
physical labels which started at $N$. Use the
small signed radii of [the release estimate](release.md)
on these labels and on the short entries when
estimating only the terms joining the two lists
above $u_0$. Each such term or emitted number has
a determining set crossing at least $c H_l$ at
its joining level $l$. Thus deletion costs at most
$$
 \exp\big(C(p+1)y^P+C y\log(2+y)-cH_{u_0}/b_N\big).
$$
Use the forward identities on the actual profiles,
retaining the number supports. A starting number
without remaining variables never joins. This
estimate restores all the signed radii. In the
remaining product at $u_0$ use (1) on the measured
side and the **already subtracted** physical bound
$C H_{u_0}^A$ in total over roots, including all
pending numbers as in (2) of the release proof.

For precision, propagate a surviving measured
increment below $u_0$ by giving each physical mark
and each measured occurrence radius
$\exp(-C(1+u_0)\log(2+y))$, with the constant
also covering the fixed $A$. The linear estimates
with restricted frames cost at most $(1+y)^C$
per step and the nonlinear estimates are geometric
while the total fits the $y^{-5}$ threshold. The
remaining numbers from (2) are kept outside the
propagation. Telescope at one surviving occurrence.
Since $u_0\le C(1+y^{1/3})$, restoring all these
radii costs less than $M^\epsilon$ eventually.
The fixed output costs a constant. Consequently
all terms with an increment in (1) cost at most
$C M^{-1/2}$. There was no use of a terminal
absolute bound exponential in $V_{u_0}$.

Finally repeat the pure comparison only down to
the level $v$ with $M_{v,N}\le M^{1/3}<
M_{v-1,N}$. Entries connecting different groups,
or escaping a common lifted neighborhood of a
group of radius $M^{1/2}/4$, pay a spare cover at
least $c M^{1/6}/b_N$ at the first such join or
escape, up to one delayed ratio. An inherited
sequence of shorter moves obeys the same bound
with a factor $C(1+N)$ in the denominator by
summing their displacements. This pays even the
initial radii in the **logarithm** of their cost,
which are polynomial in $y$. All remaining terms
agree with the corresponding local-reference
terms including the projected frames and masks by
[the lift comparison](sectors.md). From $v$
onward the pure increments already cost
$C_\epsilon M^{-2/9+\epsilon}$ by (1) with $v$
as stop, including the missed ratio. Sum all later
emissions and evaluate on the reference by the
same fixed final estimate. This identifies the
scalar in (1) to $C M^{-1/6}$ with the product of
the local reference moments. Groups fit a common
lift since $p M^{1/2}/M\to0$.
