# The full mean series at vanishing physical bare mass

## One temperature and three measured descents

Use [the actual compact law](finite.md) and take
$a=1/(32\cdot3^j)$, $N=32\cdot3^{2j}$, $\alpha=\log(1/a)$,
$\ell=1+\log\alpha$, $g_o^{-2}=K_o\alpha$ for fixed
positive $K_o$ in each block. Use

$$
                    a/\sqrt\ell\le m\le a.
$$

All inverses, equations, corrections and the original divisor
use the same mass. In particular $2m/a\to0$ on the lower
edge. This is an expanding cube, not a cylinder.
Take any fixed finite family of nested positive widths
$ab=3^l/32$ with fixed integer $l$ on the aligned ternary
grid. Use a fixed compact lift in the four signed periods.

For each exterior label choose its own width and any of these
routes on the successive digits in decreasing place order.

1. The [actual mean](block.md). At place $h$ in a cell of side
   $3h$, go from its root to $(h,h,h,h)$ relative to that root
   by increasing axes. Go from there to the lower corner of
   the digit child, again in increasing axes.
2. Go directly from the root to the digit corner in order $1234$.
3. Go directly in order $2341$.

All edges expand to the original straight products, with
actual inverses. Let $R_{i,x}$ return color from $x$ to
the corner of its width, with the spin sign. For bounded
deterministic color and spin data $f_i$ on the sites in the
compact box use

$$
 v_i(x)=a^2 R_{i,x}^T f_i(ax),\qquad
 E_i=a^{-1/2}v_i^T D_m\lambda,\qquad O_i=a^{1/2}v_i^T\lambda .
$$

For route one and cellwise constant data these are
$(ab)^{3/2}\sqrt b Q_bD_m\lambda$ and
$(ab)^{5/2} Q_b\lambda/\sqrt b$ against those data, before
any noise. Use [the whole equation correction](spectral.md)
with both chiralities, equation tags $\xi$ first, ordinary
tags $\theta$ next. For each list allow
$\sum_{\substack{i\\\mathrm{labels}}}r_i\|f_i\|_\infty\le R$
at any fixed radius $R$, with nonnegative radii $r_i$.

## A trace over the root color

For a fixed cell of side $b$, deterministic spin data of
norm $\le b^{-2}$ per site and one semisimple root color,
consider the column transported to the sites as above.
For an orthonormal basis of all semisimple colors denote
the columns on the **same** spin data by $v_\nu$. For ternary
$u\le b$ let

$$
 Z_u'=\sum_{\substack{I\\\mathrm{descendants\ of\ side}\ u}}
      \sum_{\substack{\nu\\\mathrm{root\ colors}}}
          \mathbb E_m\langle(v_\nu)_I,B_t(v_\nu)_I\rangle ,
 \qquad t=m/\sqrt{1-m^2}.
$$

The restrictions include transport from the original corner.
All summands are nonnegative. Take $u$ first the least ternary
power above $\alpha^{1+\epsilon/4}$ with
$\epsilon=1/500000$. By [pressure.md](pressure.md)

$$
 Z_u'\le C u^4 V^{-1}\mathbb E_m\operatorname{Tr} B_t
                       \le C\alpha^{-\epsilon} .
$$

Indeed the column norm on one such cell is at most $(u/b)^2$.
Use the trace of the compression there and translate the site
trace with signs. No independence of the column is needed.

To estimate $Z_{3n}'-Z_n'$ consider two distinct children
of a common parent. In the color sum the common rotation
from the original root to the start of the two branching
paths cancels **pointwise**, by summing the outer products
of its orthonormal basis. This includes the initial trip
to the center for the actual path, even when this trip or
an earlier ancestor retraces a tested bond. The resulting
columns start at that center or at the parent corner for the
two direct orders. Divide each by $(n/b)^2$, obtaining site
bounds $n^{-2}$. A change deleting $l$ layers costs
$C\sqrt{l/n}$ by the operator norm of $B_t$.

Here is the separating geometry in a direction of differing
digits. Denote the smaller digit by $i$ and the larger by
$j'$ for this paragraph.

* On a direct path use the band just **below** $c=j'n$
  with the larger digit crossing it. The smaller child
  avoids it after a deletion at its upper edge if necessary.
* On a centered path with $i=0$ use the band below $c=n$.
  Only the smaller digit crosses the band, backwards.
  With $i=1,j'=2$ use the band below $c=2n$. Only the
  larger digit crosses it, forwards.

For the centered descent, if the endpoint has distance
$l$ or more from the upper face of a child on this axis,
the whole path **inside that child** has distance at least
$l/3$ from that face. Indeed the first digit below two at
place $h$ leaves a gap at least $h$ on its visit and on
all later visits, while the endpoint gap is at most $3h$.
Earlier visits leave at least the same gap. For an all-two
endpoint the gap is one. Thus even the backward traversal
is single on every retained row. The other child has no
axial bond there. All traversals of the selected interval
use one and the same line, and **no other free axial line**
in that interval occurs in either column.

For $u\le n<\alpha^8$ take the $L$ starts immediately
below $c$ with $L$ of [passages.md](passages.md). Delete
$4L$ layers below $c$. Use its one-window Gaussian bound
on the normalized columns. The total cost on these levels
is at most

$$
                  C(\sqrt{L/u}+\ell\sqrt\delta).
$$

The layer costs sum geometrically and there are $O(\ell)$
levels. The $81\cdot80$ pairs per parent and $(b/(3n))^4$
parents cancel the normalization $(n/b)^4$ up to a fixed
constant, including the color sum.

For $n\ge\alpha^8$ take $l'=\lfloor n/\alpha^4\rfloor$,
delete $12l'$ layers below $c$, and put the binary windows
in $[c-3l',c-2l')$. The largest $k$ with $16d'2^k\le l'/2$
satisfies $k\ge c_1\log n$ since $d'=O(\alpha^{44/25})$.
The supports of both columns are in the exterior of the
parent chosen in passages.md, including both buffers and
all margins. The deletion is only for the child ending at
$c$, if present. The other child starts at or above $c$.
The part of the traversal outside the chosen parent is
known after restoring the unused windows. A matrix-unit
expansion of the parent rotation leaves column norms at
most one. Its inverse uses transposed entries. Therefore
the total over the larger levels is bounded by

$$
 C\sum_{\substack{\alpha^8\le n<b\\\mathrm{ternary\ scales}}}
       \left(\alpha^{-2}+\ell(\delta/\log n+\sqrt\eta)+\alpha^{-3}\right)
       \le C(\alpha^{-1}+\ell^2\delta+\alpha\ell\sqrt\eta).
$$

Here $\eta=\ell^C\alpha^{-56/25}$, $\delta=\ell^C\alpha^{-23/100}$,
so every term vanishes. This argument avoids a rank estimate
on translated tree columns. It works directly on the measured
centered paths.

For each physical tag decompose its bounded color data in
the fixed orthonormal basis, applying the trace estimate to
each spin profile separately. The number of cells meeting
the compact box is bounded and $a^2=(ab)^2 b^{-2}$. Since
$G=m D_m^{-1}$ satisfies $G^*G=GG^*=B_t$, for the semisimple
part $v_i^{\rm ss}$ of every unit-bounded tag,

$$
 \mathbb E_m\big(\|G v_i^{\rm ss}\|^2+\|G^* v_i^{\rm ss}\|^2\big)
                 \le C\ell^C\alpha^{-\epsilon/8}.
$$

The same holds with conjugated data or a fixed spin matrix.
This estimate was taken before the terminal-graph projection.


## Which mixed paths survive

Write $M_{ij}=v_i^T C^{-1}v_j$ for the mixed block.
At equal routes the aligned smaller cell has exactly the
same suffix from its corner. Orthogonality cancels it.
Keep the remaining signed adjoint product $G_{ij}$ between
the two roots or its inverse according to the row order.
At unequal routes use only

$$
 G_{ij}=\operatorname{Ad}(\widehat f_{A_i})
                 \Pi_{\mathfrak z}\operatorname{Ad}(\widehat f_{A_j})^{-1}.
$$

Here $A_i,A_j$ are the two roots, $\Pi_{\mathfrak z}$ projects
to the Lie center and $\widehat f_A$ lifts a component frame
of [paths.md](paths.md). This part is exact on every route.
Take $M^*_{ij}$ to be the discrete $a^4$ sum of
$f_i^T G_{ij} C^{-1} f_j$ over the common cells.
Every fixed connector belongs to the same finite terminal
graph, including on repeated and subdivided subedges.

We give a quantitative argument for unequal routes with
arbitrary bounded arrays. In a smaller cell of side $b_*$
use all aligned ternary places

$$
                     b_*/\alpha^{12}\le h\le b_*/\alpha^6.
$$

For the centered versus a direct route use the digit
$(2,2,2,2)$. The first outgoing run from the center,
on axis one, has transverse coordinates $h$ modulo $3h$.
It differs from all earlier centered lines, from both
direct orders at this digit, and from all later runs whose
first coordinates are already beyond it. Earlier direct
axial ranges end before the interior of this run.
For the two direct orders use digits nonzero on axes one
and two. Axis one at this place runs at distinct transverse
second coordinates. On a fraction at most $(80/81)^J$
of the cell no selected place works, $J$ the number of places.
On a successful place use $L$ starts near the middle of
the indicated run, away from its ends.

In the squared reading at $x,y$ take full smaller cells
for exceptional counts. For fixed $y$ the two paths have
$O(1+\log N)$ transverse second coordinates of first-axis
runs. At each tested place the selected transverse coordinate
of $x$ takes $b_* /(3h)$ equally populated values, using
the chosen digit pattern or its necessary fixed coordinates.
Thus matching a $y$ line at any such place costs fraction
$O((1+\log N)\alpha^{-6})$. Also exclude $y$ with first
coordinate within $10 b_* /\alpha^6$ of the tested band,
costing $O(\alpha^{-6})$ for a band chosen from $x$.
Only $O(\ell)$ ancestor runs of either $x$ path can then
use free lines in this window. The later $x$ paths are
beyond it. For $y$ all places below $b_* /\alpha^6$ are
inside a child box avoiding the band. This last exclusion
is useful because centered paths can reverse on many
ancestor levels. Use the one-window estimate in passages.md
with $q=O(\ell)$ on the four paths. The single occurrence
averages to zero in semisimple directions. This proves

$$
 \mathbb E_m |M_{ij}-M^*_{ij}|^2
        \le C\big((80/81)^J+\alpha^{-5}+\ell\sqrt\delta\big)
$$

for unit data. Since $J\to\infty$, this tends to zero.
The powers $a^4$ pay the full-cell counts on a compact lift.

For terminal products use the fundamental subintervals of
[the common graph](paths.md) and all the new connectors.
On each distinct subinterval choose a private straight run
of $L$ starts in its interior. For the polygon version each
nonzero component tick eventually spans more than $L$, and
the monotone ticks on a segment therefore use a bounded
number of other axial lines in such a window. Common starts,
overlaps and repeats have been subdivided before this step.
The first window estimate and telescoping give error
$C_{\rm graph}\sqrt\delta$ in variation from independent
Haar in the prescribed cosets. The vertex components have
the common uniform frame law by simultaneous site changes.
Denote this joint graph probability by $H_{\rm graph}$.
In particular we have not averaged two coincident connectors
independently.


## The ordinary central block

Put $\mu=m/a$. For ordinary tags on central directions let
$F_i$ be the piecewise constant function on physical fine
cubes obtained from the central part of $f_i$ in a common
parallel frame, transported from its corner by the inverse
component action. Use the spin signs of the lift. Define

$$
 N^*_{ij}=\int_{\mathbb R^4}\widehat F_i(-p)^T
    \left(\mu+\tfrac i2\gamma\cdot p\right)^{-1}
             C^{-1}\widehat F_j(p)\,\frac{d^4p}{(2\pi)^4},
 \qquad
 \widehat F(p)=\int e^{-ip\cdot X}F(X)\,d^4 X .
$$

This is uniformly bounded on unit data, including $\mu=0$.
At momenta below one use $C/|p|$ against the two one-norms.
Above one use Plancherel. The same estimates imply continuity
at zero, uniformly on the given compact support, by first
removing a small ball. At fixed physical profiles the central
surplus therefore has an actual massless limit when $\mu\to0$.
For instance apply the massless Dirac operator divided by
two, transposed by parts, to one compact test. The inverse
then cancels, giving the integral of the remaining spin
pairing by $C^{-1}$. Use two spin components pairing
nontrivially on one common real bump and the same central
direction in one cell.

Here is the uniform comparison with the lattice array.
Unwind the component frame on the lift. The four commuting
orthogonal holonomies and signs on the center split unitarily
into finitely many joint characters, with conjugate characters
paired in the bilinear form. Their physical momentum meshes have
width $\Delta=2\pi/(aN)$ and one of finitely many shifts.
Counting Fourier transformation on the grid gives the same
bilinear formula with $a D_m(ap)^{-1}$ in place of the
resolvent, the grid transforms $a^4$ times the site sums,
the centered Brillouin cube and mesh measure $(aN)^{-4}$.
The multiplier is bounded by $C/(\mu+|p|)$ by the free
symbol of pressure.md. Through any radius $r\in(0,1)$
the contribution costs at most
$C(r^3+\Delta^3+\Delta^4/\mu)$, by bounded transforms,
the finite shift list and counting shells. This pays even
an exact spin zero from a component holonomy. Here
$\Delta^4/\mu\le C a^4\sqrt\ell$. Above any fixed $R_0>1$
the cost is $C/R_0$ by discrete Plancherel. In between,
$D_m(ap)/a=\mu+i\gamma\cdot p/2+O_{R_0}(a)$, and transforming
the fine cubes instead of their corner samples costs
$O_{R_0}(a)$ by the phase difference. All transforms have
uniform first derivatives by compact support and the
one-norm bound, so mesh quadrature on this annulus costs
$O_{r,R_0}(\Delta)$. Taking the two radial cutoffs out
proves the desired uniform $o(1)$, including for arrays
varying with the cutoff. This comparison uses no inverse on
an exactly singular field. At fixed period a twisted zero
mode would require additional control as $\mu\to0$.
The present claim uses the stated expanding periods.

## Absolute series with the actual divisor

Let $\nu$ be the terminal-graph measures of all the corrected
exterior coefficients, divided by $Z_m$. For a list of radii
use $\|\cdot\|_r$ for the sum of total variation masses
times the product of the radii of the labels in each coefficient.
Use the corresponding scalar absolute norm before pushforward.
Then

$$
 \begin{aligned}
 \left\|\nu-
     \exp\!\left(\xi^T M^*\theta+\tfrac12\theta^T N^*\theta\right)
         H_{\rm graph}\right\|_r &\longrightarrow0,\\
 \sum_{\substack{J:\ |J|\ge l\\\mathrm{tag\ subsets}}}
       \left(\prod_{i\in J}r_i\right)\|\nu_J\|_{\rm TV}
          &\le C_{2R}2^{-l}.
 \end{aligned}
$$

In the positive interval the exact exponent has the same
form with $M$ and $N_{ij}=a v_i^T D_m^{-1}C^{-1}v_j$
by [the signed mixed identity](spectral.md). This conditional
formula multiplies the original Pfaffian, and projection
uses its own physical probability. The mixed norm and the
central ordinary norm are bounded by $C R^2$ on every
field. Orthogonality of the two Lie summands eliminates
all cross terms in these **quadratic** blocks. The
semisimple ordinary norm is bounded by $C R^2\sqrt\ell$
and its mean by $C R^2\ell^C\alpha^{-\epsilon/16}$, by
$G$ and Schwarz on each individual pair. Thus its deletion
costs at most

$$
 C R^2\ell^C\alpha^{-\epsilon/16}
                  \exp(CR^2(1+\sqrt\ell))=o_R(1).
$$

The equality follows by taking logs at fixed $R$.
All other norms are now deterministically bounded, so the
mixed squared estimate and the uniform central comparison
allow the two remaining replacements by the exponential
difference formula. Project to the graph and apply its
variation estimate to the bounded resulting coefficient
list. The common component frames in the central block enter
as vertex variables. The final readings are unchanged by
a common right change of those frames. Use the whole list,
including cross products between the two Lie summands, for
the component projection. Doubling the radii proves the tail.
Finite exhaustion gives countable summable budgets.

This estimate includes the three four-ordinary pairings and
all higher surplus degrees. The ordinary surplus vanishes
for semisimple Lie algebra and has exactly the free central
exponential otherwise. The positive interval covers every
possible kernel stratum of the massless operator by the same
undivided polynomial. At exactly zero, the balanced identity
and excess-equation vanishing continue by [finite.md](finite.md)
with $Z_0>0$. Ordinary surplus there uses the full signed
complementary minors of spectral.md. No exact-zero surplus
bound follows by inserting zero in $a/m$. All these results
are for means before independent blocking noise.

