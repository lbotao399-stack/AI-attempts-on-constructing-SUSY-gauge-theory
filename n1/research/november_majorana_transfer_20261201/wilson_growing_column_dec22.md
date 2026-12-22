# Centering a growing Wilson pair inside the physical trace

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
D02–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Target](wilson_growing_pair_target_dec22.md).

## 1. Two different operator bounds

Keep the [signed cube, $R$, paths, planes and scales of (1)](wilson_growing_pair_dec22.md)
and [two ends §§1–3](wilson_two_ends_dec22.md). In particular
$R=\lfloor\beta^{1/24000}\rfloor$, $\beta=4\log N$,
$|m|\le1/2592$. Put $r=\lfloor\sqrt R\rfloor$ and take
$1\le B\le r/100$. Translate both sites, their root and
their paths together by a spatial site $z$. Write $P_z$
for their **scalar** clover pair, including $1/(3g^2)$
and the dot in growing pair (1), before expectation.
Use deterministic complex weights $w$ with
$$
    |w(z)|\le C_0 a^3,\qquad
    \operatorname{supp}w\ \text{in a spatial box of side }C_0/a .
$$
Write $M$ for the interval of
$\sum_{z\ {\rm spatial\ sites}}w(z)P_z$ in kinetic centering,
divided by $\tau^s$ with $\tau=Z_1^{1/N}$ and $s$ the
number of slices. Take increasing times from left to right.
Use the interval from time $-4r$ through $4r$ about the
earlier center, so $s=8r+1$. It includes both branches after
common cancellation. With $\rho=T^N/Z_1$ the neutral density,
put
$$
        \mu=P^{\rm cl}_{p,p'}(u-v)\!
                         \sum_{z\ {\rm spatial\ sites}}w(z).
$$
We prove in Schatten norms, uniformly in the data above,
$$
 \boxed{\begin{aligned}
  \|M\|_{N/s}&\le C B^2,\\
  \|(M-\mu\rho^{s/N})\rho^{(N-2s)/(2N)}\|_2
     &\le C\big(R^{-3/16}(1+\log R)^{1/4}
                      +B^3(1+\log R)/r\big).
 \end{aligned}}                                                      \tag{1}
$$
The placement of the thermal factor matters. It is on the
**later** side. No factorization of histories or extra
thermal partition appears here.

## 2. A distant spectator on a bounded time strip

Take a pair of elementary scaled faces as in growing pair §2
at time distance bounded by a fixed constant, with spatial
separation at most $C_1 r$ and connecting path of length at
most $C_1 r$ with boundedly many temporal steps. Denote
the scalar product divided by three by $P_{x,y}$, with
first plane $p$ at $x$, second plane $p'$ at $y$. Write
$P_{p,p'}(x-y)$ for the elementary infinite curl projection
of growing pair §3. Take $W$ to be a second such scalar
in the same bounded time strip, its entire support at
spatial maximum distance at least $3R$ from $y$, or take
$W=1$. We claim
$$
     \left|\langle P_{x,y} W\rangle-
              P_{p,p'}(x-y)\langle W\rangle\right|
                   \le C R^{-3/8}(1+\log R)^{1/2}.                 \tag{2}
$$
The same holds for reflected leaves with their signs and
short changes of base.

Use the variable first base throughout the box of radius
$R$ about $y$, with a vertical reference at the spatial
coordinate of $y$ and a spatial final path. At the target
use the prescribed path in the bounded strip. Take a fixed
time level strictly above the entire original strip by at
least three steps. On this level use the vertical reference
followed by the coordinate paths in that slice. All the
comparisons of growing pair §2 retain their bounds.
In the local calculation the links differentiated in the
box do not occur in $W$. When the first base leaves the
strip, $W$ belongs with the fixed face in one bounded-width
end. Inside the strip use one group. Thus (2)–(4) of
growing pair apply with the unit incidence multiplied by
$\langle W\rangle$. In particular, the difference on the
left of (2) **before** the modulus varies by at most
$$
             C\big(r(1+\log R)/R+R^4/\sqrt\beta
                              +e^{-c(\log R)^2}\big)
$$
between the desired position and every site on the chosen
level within spatial distance $r$ of the reference.

To determine its constant take the average there over a
spatial cube of $L=\lfloor R^{1/4}\rfloor$ sites per side
based at the reference. The free part of the average is at
most $C L^{-3/2}$ by the projection norm in counting space
and $|\langle W\rangle|\le C$. For the actual average cut
just below this level. There is one open adjoint at the
reference vertex. The upper interval $A$ is the average
of the transported first faces with this open index, and
the lower interval $D$ contains the fixed face, the rest
of the vertical line and $W$. Both are of bounded widths
$s_A,s_D$, normalized per slice. The trace Cauchy bound is
$$
 \|\rho^{(N-2s_D)/(2N)}D\|_2\,
                 \|A\rho^{(N-2s_A)/(2N)}\|_2 .
$$
The first factor is bounded by two ends (4). Squaring the
second gives the adjacent reflected trace of $A^\dagger A$.
Across the join there is precisely the one adjoint temporal
link. Each summand has the two spatial transports, the
same fixed change of orientation under reflection and
bounded time distance. For a temporal face, interchanging
the two endpoint slices reverses the temporal axis and
requires the short change to the positive base. This follows
also by taking the adjoint of the kernel with both endpoint
entries in place. For a spatial face it is ordinary real
multiplication. Thus growing pair (5) applies to each
elementary term with length bound $C L$.

The free double average in that squared norm is bounded
by $C L^{-3}$. Indeed each of the two vectors of weights
on oriented faces has counting norm $L^{-3/2}$, including
after reflection and translation. Use the operator norm
one of the projection and the three color coordinates.
The actual square is at most
$$
                  C\left(L^{-3}+L(1+\log R)/R\right).
$$
Taking the square root and using the variation estimate
proves (2). This argument never assumes a four-face Wick
identity or a reflection symmetry interchanging time and
space.

### 2.1. A narrow interval and padding

Let $M_0$ be the weighted sum for such a single elementary
pair on an interval of bounded width $s_0$, and let
$\mu_0=P_{p,p'}(x-y)\sum_z w(z)$ with the sum over spatial
translations. In the same norms,
$$
 \|(M_0-\mu_0\rho^{s_0/N})\rho^{(N-2s_0)/(2N)}\|_2
                         \le C R^{-3/16}(1+\log R)^{1/4}.           \tag{3}
$$
Indeed the square is the average with weights
$\overline{w(z')}w(z)$ of two adjacent reflected and centered
pairs. Reflection preserves their scalar free means, since the
linear curl projection is covariant under the reflected
oriented edges and faces. For translations separated by
more than $5R$ in spatial maximum distance, (2) applies to
the unreflected pair with the other pair as spectator and
also with $W=1$. The centered result costs its right hand
side times a constant. All other translations cost a constant
by the bounded-width estimate. Their total absolute weight
is at most $C R^3 a^3$ by the maximum entry bound. This is
smaller than any fixed inverse power of $R$. Here we use
$\|w\|_1\le C$ on the full spatial counting set.

The estimate persists after padding on the left by $i$
and on the right by $j'$ neutral slices, $s=s_0+i+j'$.
For the difference $X=M_0-\mu_0\rho^{s_0/N}$ the padded
norm is
$$
       \|\rho^{i/N} X\rho^{(N-2s_0-2i)/(2N)}\|_2.
$$
Use $\|\rho^{i/N}\|_{N/i}=1$ when $i>0$. Interpolate as
in two ends (5) on the right with parameter
$2i/(N-2s_0)$ between (3) and the crude
$\|X\|_{N/s_0}\le C\beta^b$ for a fixed $b$. This uses
remaining reciprocal exponent $1/2-i/N$. Since
$i=O(r)$, the indicated upper bound changes at most by
a bounded factor. The same padding argument works with
any of the fixed polynomial upper bounds below, including
an extra explicit factor $1/\sqrt\beta$.

## 3. Estimates with only the later thermal power

We specify the operator estimates that replace the scalar
two-end estimates when the variable face is later. In each
case take a spatial sum of translates with weight $w$ and
pad the interval to the same $s$. Use one direct sum over
$z$ of the interior Gauss spaces and split $w$ into its
absolute square root and that root times its phase. The
weight satisfies the hypotheses of [raw interval §§1–2](wilson_raw_interval_dec22.md)
at **34f7f7dd1bbd39ac97fb24fa9deba959d092bd78**. Indeed
for [local sheets (1)](wilson_local_sheets_dec20.md)
at **67b8f29e152ae1f1628d682f2fe934512336972c**, at most
$C(1+1/(a\lceil\beta\rceil))^3$ spatial boxes meet the
translated support, and $a\lceil\beta\rceil\to0$.

**Earlier end.** Suppose a single designated scaled component
$\sqrt\beta q^i$ is on a spatial face of the first occupied
slice or on its outgoing transition. Allow bounded spatial
transports of length $O(R)$ and boundedly many other unscaled
entries on this end. In particular a factor
$\sqrt\beta(\operatorname{Ad}(U_f)-1)$ may supply the
designated component by raw interval (5), with the remaining
quaternion coordinates treated as unscaled. Internal temporal
fundamentals here and below come only in neighboring pairs.
With one square root of the weight on this first end the
row into the common exterior costs a constant at the normal
Schatten price of its halves, namely $1/(2N)$ each in
reciprocal exponents after division by $\sqrt\tau$.

Here are the details of uniformity in the path length. Use
$H_w,Q_w,L$ in the notation of
[clover squares (2)](wilson_clover_squares_dec20.md),
blob **0ded78c62d44813eeb5687b1d91d69ae62e5c455**, for the
finite lists of marked spatial faces and bonds. In this
paragraph $L$ is the electric weight of that proof.
For magnetic components the squared row at the spatial
end is bounded by $C H_w$ irrespective of path length.
Divide by $H_w^{1/2}$ and put this factor on the exterior
half. For a temporal component use [ordered contacts (1)](wilson_spread_contacts_dec19.md)
at **c9731e6b114babd0a7968b0387d9e152d688444f**, differentiating
the kernel at its earlier endpoint in the required frame.
The component is a signed $2d_i\log k_\beta$, using
$d_i=D_i/\sqrt\beta$. The other temporal factors are
outside this differentiation. Pass the derivative outwards
as in raw interval (4). The row of weighted derivatives
has square at most $C Q_w L^2$ in each electric tuple.
The divided row is bounded and the electric weight goes
on the adjacent half in the direct sum with the derivative
triplet retained. The commutator with the density gives
incident scaled magnetic terms and bounded relative Fock
terms. The derivative on the spatial coefficient costs
$O((1+R)/\sqrt\beta)$, by marking the hit step without
expanding the remaining matrices. All these estimates
are precisely at the cut restrictions of raw interval §2.
Only the fixed lists of original faces and their incident
bonds are needed for the weights. Derivatives on long
paths use their supremum norms. The adjoint calculation
gives the later end with a single designated component.
On a shared transition use raw interval (3), including
its bounded second derivative term, and on a single slice
use the product of the two magnetic column bounds.

For clarity, let $R_z$ in this paragraph denote the static
list on the inner cut, and let $X_z$ be the spatial map
after the distinguished factor has been removed. Include
the phase in $X_z$. For a magnetic row $U$ with entries
$\sqrt{|w(z)|}\sqrt\beta q_z^i X_z$ the factorization,
before division by $\tau$, is
$$
 (G_1^\dagger H_w^{1/2})(H_w^{-1/2}U)
                         \left(\bigoplus_z G_{R_z}\right).
$$
Indeed $U U^\dagger\le C H_w$ pointwise. For the
unspent earlier derivative row $V$ with entries
$\sqrt{|w(z)|}d_{z,i}$, put $J=Q_w^{1/2}L$ and let
$R'_z$ carry the derivative triplet at the outer edge
of the slice. Suppressing the finite contractions inside
$X_z$, the order from raw interval (4) is
$$
  \left[V\left(\bigoplus_z J^{-1}\right)\right]
  \left(\bigoplus_z J G_{R'_z}^\dagger\right)
  \left(\bigoplus_z X_z\right)
  \left(\bigoplus_z G_{R_z}\right).
$$
Here the direct sums include the spatial translates and
the open components indicated by each list. The first
bracket has norm bounded by the Casimir row square above.
The second has $2N$ norm at most
$C(N^3)^{1/(2N)}\sqrt\tau$ by taking adjoints in clover
squares (2). The last two factors use the ordinary map
bound and half norm. These are estimates of rectangular
operators before taking a trace. The commutator terms
use the magnetic factorization or its bounded-coefficient
version. This avoids summing individual operator norms
in place of the row.

**Interior.** Use the complete spatial maps on each slice
with the index $z$ held fixed. The direct sum costs at
most $(N^3)^{1/(2N)}$ per half, including marked halves.
The product over $O(r)$ steps is bounded. On all but
boundedly many cuts there are only boundedly many passing
adjoints. The product of their static costs is bounded
by $\exp(C r/R)$ by Gauss power. Treat the exceptional
neighboring pairs as in growing pair (7). The interiors
here consist of at most two simultaneous path strands
and boundedly many exceptional tensors. The spatial maps
are products of actual rotations of norm one except at
the bounded number of contractions. Long runs, including
the changes between the spatial and temporal directions,
do not require a component sum at every turn.

Applying both single-component end bounds with this
interior first gives the first line of (1). More explicitly,
if the path stays in the interval of the two leaf supports,
designate the leaves attaining its two ends. These can
always be distinct since each leaf support is one slice
or two consecutive slices. Otherwise lift the earlier
visits up to the first slice of those supports, as in raw
interval §3. For each of at most $C B^2$ errors designate
the earliest changed transition and a leaf attaining
the later end. Its compensating factor $1/\sqrt\beta$
pays for the other leaf treated as unscaled. As both
centers belong to their leaf supports, no later excursion
is present. These statements also apply to overlapping
leaves. A change on the last incoming transition below
the first leaf still reaches no later than the first
slice of its support. When both supports are the same
single slice, choose one magnetic leaf at that slice for
the later end. All unused slices cost their ordinary
neutral powers.

**Several marks at the later end.** For the second line
of (1) use instead a whole bounded-width later group
with any fixed number of scaled marks and ordinary rows
as in two ends §1. If its width is $l$ and its normalized
interval is $A_z$, the column $A$ with entries
$\sqrt{|w(z)|}A_z$ has
$$
        \|A\rho^{(N-2l)/(2N)}\|_2^2
       =\sum_{z\ {\rm spatial\ sites}}|w(z)|
                     \|A_z\rho^{(N-2l)/(2N)}\|_2^2\le C .
$$
Apply two ends (4) separately, including the common static
slots at the join of each reflected pair. The crude
$N/l$ norm of the column costs $C\beta^b$ by the triangle
inequality on $A^\dagger A$ in the $N/(2l)$ norm and
$\|w\|_1\le C$. Interpolation as in (3) with $i=s-l$
gives reciprocal exponent $1/2-(s-l)/N$ and the full
right thermal factor $\rho^{(N-2s)/(2N)}$. All preceding
slices, including the earlier weighted end, have together
reciprocal exponent $(s-l)/N$. We may include any blank
slices after the later group by first absorbing their
neutral powers into the thermal factor and using the
actual number of preceding slices for $i$. Thus
$$
 \left\|\left(\sum_{z\ {\rm spatial\ sites}}w(z) M_z\right)
                         \rho^{(N-2s)/(2N)}\right\|_2\le C           \tag{4}
$$
for these diagrams with single earlier component, interior
and later group, where $M_z$ includes padding. If all
marks are in one bounded-width strip use two ends (4)
and the padding argument directly on each translate.
Any additional scalar cost on an exceptional interior
slice is retained explicitly.

## 4. A harmonic estimate in Hilbert–Schmidt norm

Begin with the lifted increasing path from growing pair
§4, for each choice of elementary leaves. Take the
earlier center time zero, hold its leaf fixed and vary
the later positive base $x$ as in that proof. All sites,
including $x$ and the fixed face base $y$, are translated
together in the spatial sum. Use the half-box of radius
$r/2$ about the earlier center with bottom $x_0=10$.
The variable clover endpoint connector changes time by
at most one. The increasing path after lifting has its
lowest time zero. The fixed leaf, including its connector
to the center, therefore attains the first occupied slice.

Let $M(x)$ be the spatially summed padded interval for
the elementary pair divided by three as in §2. Subtract
$P_{p,p'}(x-y)(\sum_z w(z))\rho^{s/N}$ with spatial
translation sum. Multiply by the fixed right thermal
factor of (4) and call the resulting operator $H_p(x)$.
On the bottom, (3) gives the first term in the second
line of (1), since after removal of initial and final
padding all occupied times are in a bounded strip.
In the half-box $\|H_p(x)\|_2\le C$ by (4).

The link integration and cube calculation of growing pair
§2 now give in the interior
$$
                       \|\Delta H_p(x)\|_2\le C r^2/\sqrt\beta .    \tag{5}
$$
To justify the operator identity, perform product Haar
integration by parts separately at each translate, before
temporal gauge fixing, testing the interval between smooth
boundary vectors. The links varied are interior links,
with unchanged outside halves and at least two slices of
padding beyond the stencils. The two spatial endpoints of
each temporal hopping variation belong to the later group,
with their original ordered coherent integral. Neither
the fixed earlier face nor its incident links are varied.
There is no incidence term in the open half-box, and the
subtracted projection is harmonic there. On comparing
paths, every additional scaled factor lies at the later
end with bounded time spread and the spatial path lengths
are $O(r)$. The reference and sorting order are translated
unchanged, so the same spatial weights apply in each
comparison. Bound each of at most $C r^2$ terms by (4)
times $1/\sqrt\beta$. The derivative of the path itself
has at most $C r$ terms with the same denominator.
These bounds extend the identities from smooth vectors
after multiplication by the thermal factor. This proves
(5).

In more detail, each variation identity is a weak equality
of kernels of the padded interval. The boundary test vectors
depend on the two outer cuts only, so the derivatives at
the selected links see just the original densities, sources
and paths. The spatial sum at a given cutoff is finite.
Multiply the kernel identity on the right by the same
thermal power for every displacement. One may first take
finite spectral projections of this power. All individual
right-weighted errors belong to the Hilbert–Schmidt class
by (4), hence their finite sums converge in that norm as
the projections increase to the identity. The norm bound
is the triangle inequality on those operator errors.
Bounding a scalar matrix element uniformly over two unit
vectors alone would give only an operator norm.

For the difference between the actual and lifted paths
use the same operator with no free subtraction. In each
term in growing pair §4 the earliest temporal change
supplies the **single** weighted component of §3 above.
On the bottom the two scaled clovers are in one later
group, giving bound $C B^2/\sqrt\beta$ after summing the
terms. If the change touches that group merge all marks
in one bounded strip. In the interior one fixed earlier
clover may lie in the middle. Its crude cost $C\sqrt\beta$
cancels the factor from the change, exactly as in
growing pair (7). This gives $C B^2$ in norm and
$C B^2 r^2/\sqrt\beta$ for the Laplacian, by the same
argument as for (5). These estimates hold also for
centers close in time by the bottom calculation with
the indicated bounded strip enlarged.

Finally the stopped-walk identity of growing pair §4
is linear and holds for Hilbert–Schmidt operators. Take
norms after forming the walk average. In the two calculations
the bottom contributions have just been estimated. The
remaining boundary costs at most
$C B^2(B(1+\log r)/r+e^{-c(\log r)^2})$. The accumulated
Laplacian costs at most $C B^2 r^4/\sqrt\beta$.
All these fit (1). Average the sixteen choices with
their original factors. This proves the second line
of (1) for the unmodified clover coefficient.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
