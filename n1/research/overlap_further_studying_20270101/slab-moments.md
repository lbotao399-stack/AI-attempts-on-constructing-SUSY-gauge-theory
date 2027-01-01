# Reflection of a filled time circle and the vacuum component of a local word

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the original all-AP selection and
the fixed-period limits of
[Limits §§2,4](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md),
[Translations §3](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md),
and [Reflection](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md)
with zero vacuum energy in four-space and the field hypotheses
of [Sectors §§1–4](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md).
All measurements below are even separated smooth words and finite
linear combinations. Use the normalized empty reading one, in the
massless theory. The index of a lattice is taken to its limit at
each period $L$ before $L$ grows. No estimate on a difference of
pressures or a correlation length at finite $L$ is used.

Choose any one coordinate as time. Let $B$ be a fixed word in a
slab $[-a,a]$ with compact spatial supports. Write $B^\theta$
for its reflection through zero and $B(t)$ for its translate.
We use words with strictly ordered, disjoint time intervals
for their factors or finite sums of these. This also covers
the unit. More generally it suffices to have bounded slab
operators in Sectors (1a) and their reflected operators.
Write $z_B$ for the multiplication function on invariant
vectors of the compression of that slab operator between
vacuum projections. Enlarging its heat margins has no effect
on $z_B$. The following applies to a time choice for which
the hypotheses hold. For the mass and its reflection the
four axes are equivalent by proper signed permutations.

## 1. An upper bound independent of the macroscopic positions

Fix finitely many such words $B_i$. If their centers have
pairwise circular time distances at least $\delta L$, with
$\delta>0$ fixed, then for any sufficiently large fixed
power of two $m$,
\[
 \limsup_{L\to\infty}\ \sup
    \left|\omega_L\!\left(\prod_i B_i(t_i,\mathbf x_i)\right)\right|
      \le \prod_i
       \left(\int |z_{B_i}|^m\,d\mu_{\rm sec}\right)^{1/m}.          \tag{1}
\]
The spatial translations may depend arbitrarily on the period.
In particular a **single** word with zero vacuum compression
gives a uniform zero limit. The result is also true for one
word. With one word one can use the ordinary fixed-window limit.

Here is a proof keeping the number of reflected copies fixed.
Partition the time circle into $m$ cells of width $b=L/m$
with $1/m<\delta$. Choose the offset avoiding all supports,
possible since their number and widths are fixed. No cell
contains two marks. Apply the one-axis chessboard inequality
of Limits §4, also valid when a mark is a word. In detail, for
each cell transport its contents back by alternating reflection
to the reference cell. The absolute expectation is bounded by
the product, over occupied cells, of the $m$-th roots of the
absolute expectations with that single pattern filled everywhere.
This follows by half-circle Cauchy–Schwarz on the finite alphabet
of transported words, then maximizing the normalized value with
a longest constant run, as in that proof. Positivity and real
translation invariance hold after the cutoff at each fixed
period. Reflections of these even words are periodic on a full
turn. In particular this step needs no divisibility or spin
continuation of a new bare mesh.

## 2. Moving the filled pattern

Consider any one pattern $B$ of half-width $a$, for now possibly
depending on $L$. For $a<t<b-a$ let $W_m(t;B)$ denote the filled
expectation in absolute value. Its even cells contain $B$ at
$2j b+t$, its odd cells $B^\theta$ at $2(j+1)b-t$.
Translation invariance removes the spatial center. For
$a<t,s<b-a$ one has
\[
       W_m((t+s)/2;B)^2\le W_m(t;B)\,W_m(s;B).                       \tag{2}
\]
Indeed use the $t$ pattern in the even cells and the $s$
pattern in the odd ones. A single translation by $(s-t)/2$
takes it to the midpoint pattern. The same chessboard
inequality proves (2). This step uses two different placements
as the two cell letters, without a variation of the period.
Thus on every compact subinterval the maximum is at an end,
by dyadic interpolation and continuity. The assertion includes
zero endpoint values.

For (1), a small adjustment of the offset allows all centers
distance at least $h$ from the faces, for any fixed $h>a$ and
large $L$. Bound each filled word by the maximum at $h,b-h$.
In either endpoint pattern group the close neighbors across
alternate faces. Each pair is one of
\[
        B^\theta(-h)B(h),\qquad B(-h)B^\theta(h).                   \tag{3}
\]
Both are reflection invariant about their new center. The
centers of these identical pairs are spaced $2b$ apart.
If $m>2$ this is a midpoint filling for $m/2$ cells after
a common translation. Repeat the endpoint argument at
$h_2=4h$, then $h_3=4^2 h$, and so on. At $m=2$ the bound
is already the absolute value of a single pair of the current
blocks. For a starting $m=2^j$ there are at most $2^j$
endpoint choices. Each final word has fixed support at
fixed $h$ and $m$, with all its elementary blocks separated
in time by gaps tending to infinity with $h$. This follows
from the bound $a+h+\cdots+4^{i-1}h$ on the half-width
after $i$ pairings. The argument also proves the same bound
on $W_m(b/2;B)$ directly.

First let $L$ increase for these fixed windows. Then let
$h$ increase. Insert the bounded slab operators of Sectors
(1a) on four-space with the intervening heat factors.
Each such factor tends strongly to the vacuum projection,
and each slab has fixed norm. Compressing gives products
of multiplication operators by Sectors, Theorems 2–4.
For smooth ordered fields the assertion follows also by
applying the sector decomposition to the heat representation,
using the common energy bounds. The reflected word has
compression $\overline{z_B}$. In every endpoint word there
are $m/2$ original and $m/2$ reflected factors. Hence all
the absolute values have limit $\int |z_B|^m\,d\mu_{\rm sec}$.
Taking roots proves (1).

## 3. Replacing a fixed local block

We record two consequences. Use a nonnegative radial smooth
unit-integral mass profile with fixed compact support. Write $S$
for its chiral mass, $\overline S$ for the reflected mass and
$B=(S+\overline S)/2$. By
[Neutral test §2](neutral-test.md), $z_S=z_{\overline S}=v$
with $v$ real and $v^2=\xi\ge0$. Thus at macroscopically
separated slab times one may interchange the three fields
at any subset of centers with $o(1)$ error, by (1) on their
differences. In particular for $2k$ marks the upper bound in
(1) is $\xi^k$.

For fixed $B_1,\ldots,B_n$ in one column, let $C_h$ be their
product at times that are fixed for fixed $h$ and whose gaps
tend to infinity with $h$. Then
\[
             z_{C_h}\longrightarrow\prod_i z_{B_i}
                         \quad\text{in each finite }L^p.             \tag{4}
\]
On the vacuum vector this is strong heat convergence as
above, giving $L^2$ convergence of the multiplication functions.
Uniform norm bounds for the factors give the other exponents.
In particular if every $B_i$ is the real mass, $C_h$ can
be replaced by $\xi^{\lfloor n/2\rfloor}$ times the unit
or one real mass according to parity, when other columns are
at macroscopically separated times on this axis. Indeed (1)
bounds the replacement error by the norm in (4) times
uniformly bounded factors. The limits are always first in
$L$, then in $h$. Here the projections in (4) must be
taken along the chosen time axis. We give the version for
a column in another direction next.

## 4. Two transverse columns without a rotation of the finite box

Fix axes 1 and 2. Place a bounded number of real masses in
each of two columns parallel to axis 1. Within a column the
first coordinates lie in $[-C h,C h]$ with gaps at least $h$,
the other coordinates fixed. The two columns differ in the
second coordinate by circular distance at least $\delta L$.
Either column, with $n$ marks, may be replaced by
\[
    D_n=\xi^{\lfloor n/2\rfloor}
         \begin{cases}1& n\text{ even},\\ B& n\text{ odd},\end{cases} \tag{5}
\]
using a real mass at the column center. The error tends to
zero first in upper limit as $L$ grows, then as $h$ grows.
One can use different sizes for the columns. The positions
within them are fixed for each $h$, or chosen from finitely
many such patterns.

Here is a direct proof which does not require distinct
axis-2 times inside one column. Apply the chessboard and
endpoint steps of §§1–2 along axis 2 to the difference of
the column and (5), with the other column as spectator.
These are legal cell words since all individual supports
inside a column are disjoint. The endpoint parameter in
that argument is now $H=(10+10C)h$. Keep $h,H$ fixed as
$L$ tends to infinity. The resulting finitely many compact
windows each contain copies of just one column or of the
difference, with their second coordinates separated by at
least $2H$. In the four-space limit rotate the direction
$(e_1+e_2)/\sqrt2$ to time. Between copies, the projection
gaps are at least $(2H-2Ch)/\sqrt2$, within a copy at least
$h/\sqrt2$. These assertions apply termwise after expanding
each difference. The real radial mass is invariant under
proper rotations and its reflection is itself.

For precision about the spatial translations in the heat
argument, the operators of a single mass are spatial
translates of one bounded slab operator. Between them one
has heat factors times spatial translations. Their strong
limit on each fixed vector is the vacuum projection:
on its complement the norm is the decaying heat norm
independently of the translations, and on the vacuum space
the translations act trivially. Move the exterior spatial
translations to the vacuum vector. The product therefore
has the limit given by the product of the functions $v$.
Every copy of the difference contributes
$v^n-\xi^{\lfloor n/2\rfloor}v^{n\bmod 2}=0$ in that
evaluation, and the spectator filling stays bounded.
Thus the required replacement has vanishing error. No
angular symmetry of a finite torus was used.
