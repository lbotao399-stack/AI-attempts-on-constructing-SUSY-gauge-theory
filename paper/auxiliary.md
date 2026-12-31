# At positive evolution time every real mass gives a positive auxiliary vacuum

[Two-link reflection](reflection.md) · [Exterior integral](fock.md) · [Ordered pairs](chiral-weights.md) · [November comparison](chiral-source.md)

Take any even matter period $N\ge2$, a finite real $\beta$ and
the article's [plaquette weight](../formal/overlay/Paper/Target.lean)
with **IsCutoff**. For the [auxiliary integral](reflection.md#the-auxiliary-integral-on-the-articles-lattice)
with comparison mass $m$ and evolution time $u$,

$$
\boxed{\qquad u>0,\quad m\in\mathbb R
       \quad\Longrightarrow\quad \widetilde N(1)>0 .\qquad}
$$

At $u=0$ the vacuum vanishes exactly at $m=-1$.
For nonnegative $m$ we can bound the integrand on every gauge
field. Negative $m$ requires a different argument. We keep one
term in the sum of squares **after** integrating each half.

## Every coefficient at finite time

First fix all links. For a one-particle map $T$, $\Gamma(T)$
acts by $T$ in each occupied slot. Use
$E=e^{2uH_W}$ at twice the evolution time in
[the exterior integral](fock.md#the-exact-finite-time-integral).
For skew $A$ the pair state $\mathcal P(A)$ has coefficient
$\operatorname{Pf}(A_{S,S})$ on the wedge of the ordered slots
$S$. This follows by expanding the creation exponential.
The matrix $E$ is positive definite. The real skew unitary $J_{\rm spin}$ pairs
consecutive spins within each chirality, and
$H_WJ_{\rm spin}=J_{\rm spin}\overline{H_W}$. Hence

$$
e^{uH_W}J_{\rm spin}(e^{uH_W})^T=EJ_{\rm spin},\qquad
\Gamma(e^{uH_W})\mathcal P(J_{\rm spin})=\mathcal P(EJ_{\rm spin}).
$$

Use the [operator column](fock.md#the-ordered-identity) $X$.
Order the pairs by chirality, site and color, in the natural
spin order inside each pair. With $C=J_{\rm spin}\gamma_5$ the
operator $B=X^TCX/2$ contributes
$a_1^\dagger a_2^\dagger$ on each positive pair and $-a_1a_2$ on
each negative pair, with $1,2$ local to each pair. The local exponents
square to zero and commute on distinct pairs. Select a subset $s$ of
the $6N^4$ pairs in $e^{mB}$. The bra $\Omega_+$ has every positive
pair filled. To reach it the ket must have precisely the occupation
$S$ obtained by toggling the two slots of every pair in $s$ from
that reference. Both local matrix elements are $+1$, since
$-a_1a_2|12\rangle=|0\rangle$. The fixed-link vacuum therefore equals

$$
\begin{aligned}
\langle\Omega_+,e^{mB}\Gamma(e^{uH_W})\mathcal P(J_{\rm spin})\rangle
&=\sum_{\substack{s\subseteq\{\text{all pairs}\}\\\text{pair subsets}}}
    m^{|s|}\operatorname{Pf}\bigl((EJ_{\rm spin})_{S,S}\bigr)\\
&=\sum_{\substack{s\subseteq\{\text{all pairs}\}\\\text{pair subsets}}}
    m^{|s|}\sqrt{\det E_{S,S}} .
\end{aligned}
$$

Indeed $S$ contains whole pairs, so the squared Pfaffian is
$\det E_{S,S}>0$, also for $S$ empty, whose determinant is one.
At $u=0$ every Pfaffian is one. Continuity fixes each root.
In the [permutation formula](../formal/overlay/Paper/MixedDet.lean)
the same assertion uses the ratio to the Pfaffian at the identity.
This cancels the normalization for that particular number of pairs.
The entire polynomial then equals $(1+m)^{6N^4}$ at $u=0$.

For a check in the original variables, the scalar in the finite-time
identity is $\det(1+E)^{1/2}$. Integration of a selected contact
pair in $\sigma=\lambda+\xi$ gives $p_i-1$. Here $p_i$ is the
product of the two $\lambda$ generators in the
[order of the article](chiral-weights.md#one-sign-for-every-subset-of-pairs),
which reverses the negative pair to include the sign of $C$.
The [mass polynomial](chiral-weights.md#the-mass-polynomial) thus gives

$$
\frac{\langle\Omega_+,e^{mB}\Gamma(e^{uH_W})\mathcal P(J_{\rm spin})\rangle}
 {\det(1+E)^{1/2}}
=\frac{\operatorname{Pf}\bigl(C[m+(1-m)D_u]\bigr)}{\operatorname{Pf}C},
\qquad D_u=\tfrac12(1+\gamma_5\tanh(uH_W)).
$$

The polynomial argument covers $m=1$. The right hand side there is
one, which checks the sum of the coefficients. The divisor depends
on the gauge field.

## A lower bound for nonnegative mass

Use the unit coordinate wedge with occupied slots $S$. Its diagonal
matrix element under $\Gamma(E)=\exp(2u\,d\Gamma(H_W))$ is
$\det E_{S,S}$. In an orthonormal eigenbasis of $d\Gamma(H_W)$,
the squared moduli of the expansion coefficients sum to one.
Convexity of the exponential therefore gives

$$
\sqrt{\det E_{S,S}}\ \ge\
 \exp\!\left(u\operatorname{Tr}\bigl((H_W)_{S,S}\bigr)\right).
$$

In fact the expectation of $d\Gamma(H_W)$, the sum of one-particle
actions on this wedge, is the sum of the diagonal entries in $S$.
For $N\ge2$ no shift is diagonal in sites, including signed shifts
with arbitrary gauge transport. The diagonal of
$H_W$ is $3\gamma_5$ by the [Wilson formula](../formal/overlay/Paper/Step02.lean).
A positive pair contributes $6$ to this trace when kept and zero
when toggled. A negative pair contributes zero when absent and
$-6$ when toggled. There are $3N^4$ of each kind. Summing the
lower bounds for $m\ge0$ gives

$$
\begin{aligned}
\langle\Omega_+,e^{mB}\Gamma(e^{uH_W})\mathcal P(J_{\rm spin})\rangle
 &\ge(e^{6u}+m)^{3N^4}(1+m e^{-6u})^{3N^4}\\
 &=(e^{3u}+m e^{-3u})^{6N^4}.
\end{aligned}
$$

The pure gauge integral is positive by continuity at identity
links. Thus this proves the claim for $m\ge0$, including $m=0$.

## Keep just the entry creations

For $m\ne0$, cut the gauge time circle at $0,N$ as in the
[proof of the Gram formula](reflection.md#the-positive-form).
Fix the common boundary links $x$. Write $V,W$ for two independent
configurations of the positive interior, including the links meeting
the planes. Use $d\mu_x$ for product Haar measure there times that
half's plaquette weights, and $d\nu$ for Haar measure on the common
boundary times the boundary weights. Neither measure is divided by
its total mass.

There are $N/2$ matter time slices per half and
$r=6N^4$ one-particle slots in a half. Let $H_+(V)$ be the
compression of $H_W$ to those slots. The entry channel $D_0(V)$
in [the crossing calculation](reflection.md#the-entry-and-exit-channels)
maps boundary vectors into the first slice, with spin projection
$(1-\gamma_3)/2$ and real orthogonal color transport.
At each boundary site and color choose an orthonormal spin
basis diagonalizing $\gamma_3$. The two $+1$ spin directions
are killed by $D_0$. We still use the full map in products
$D_0(V)D_0(W)^\dagger$, but only the two $-1$ directions
contribute to the channel sum. For each of the resulting $6N^3$ boundary
vectors $e_j$, a creation with remaining time $s$ inserts the column

$$
v_j(V,s)=e^{sH_+(V)}D_0(V)e_j .
$$

To see its coefficient, expand the evolution in ordered crossing
times, keeping the two interior evolutions exact. The term with
$k$ crossings is bounded in norm after time integration and
before gauge integration by the product
of $e^{u(\|A_+\|+\|A_-\|)}$ and
$u^k(\|C_0\|+\|C_1\|)^k/k!$, using the interior and crossing
generators of the Gram formula. Expanding both crossings into their
finite channels gives the same bound with the sum of the channel
norms. All bounds are finite uniformly in the links for fixed $N,u$.
Every ordered list gives an integrated square by the same parity
calculation. In particular for an even number $r$ of odd channels,
the phase is $\mathrm i^r(-1)^{r(r-1)/2}=1$.

Keep only lists of **exactly $r$ creations at entry**. Moving the
interior evolutions to the right uses
$\Gamma(T)a^\dagger(v)=a^\dagger(Tv)\Gamma(T)$.
Only the empty component of the starting pair state survives the
$r$ creations, with coefficient one. The resulting top wedge has
coefficient $\det[v_{j_1}(V,s_1),\ldots,v_{j_r}(V,s_r)]$, in the
operator order $0<s_1<\cdots<s_r<u$. Indeed the leftmost
creation occurs at elapsed time $u-s_1$, and acting on the left
wedges its column in the first position. Row order throughout
is the fixed order of the half-wedge. In the final mass exponential
every negative pair must be removed, and no positive creation can
act. Thus the half amplitude is this determinant times $m^{r/4}$,
up to a single fixed orientation sign. The two signs cancel in
the square.

Define the matrix between two interiors by

$$
K(V,W)=\int_0^u
 e^{sH_+(V)} D_0(V)D_0(W)^\dagger e^{sH_+(W)}\,ds.
$$

Expand the square after integrating the half amplitude. A simultaneous
permutation of the $r$ time and channel labels changes both
determinants by the same sign. Thus the sum over all channel lists
on the ordered simplex equals $1/r!$ times the same sum on the cube.
On that cube expand both determinants. Each column integrates and
sums independently to one entry of $K$. Fixing the first permutation
leaves the determinant expansion in the relative permutation. The
$r!$ equal copies cancel the simplex factor. Consequently

$$
\boxed{\displaystyle
 \widetilde N(1)\ \ge\ |m|^{r/2}
 \int d\nu(x)\int d\mu_x(V)\int d\mu_x(W)\ \det K(V,W).}
$$

The two configurations in this formula are independent at fixed
$x$. Strict positivity only on the diagonal $V=W$ would not
suffice.

## No cancellation between two interiors

Restrict $J_{\rm spin}$ to the half and write it as $J$ here.
The entry projection is real and commutes with $J$. Adjoint
transports are real, and the interior Wilson matrices satisfy
$H_+J=J\overline{H_+}$, also after removing the crossing hops.
The sum of the two retained spin projectors is
$(1-\gamma_3)/2$. Thus the full boundary product
$D_0(V)D_0(W)^\dagger$ intertwines $J$ with conjugation.
The identity $KJ=J\overline K$ follows by the exponential series,
multiplication and integration in $s$. In particular $K$ need not be Hermitian.

For a direct sign proof take $M=KK^\dagger$. Then

$$
KJK^T=J\overline K K^T=JM^T=MJ,\qquad
\det K=\frac{\operatorname{Pf}(JM^T)}{\operatorname{Pf}J}.
$$

The transpose $M^T$ is positive semidefinite. Replacing $M$ by
$(1-t)1+tM$ preserves the skew symmetry of the numerator matrix.
For $0\le t<1$ the squared ratio equals
$\det((1-t)1+tM)>0$. The ratio starts at one. Continuity gives
$\det K\ge0$ at $t=1$.
[The algebraic proof](../formal/overlay/Paper/MixedDet.lean) and
[the integral proof](../formal/overlay/Paper/EntryIntegral.lean)
allow different matrices on the two sides.

## Why the entry reaches every spin

It remains to show $\det K(1,1)>0$ at identity links. For a vector
$w$ in its kernel,

$$
0=\int_0^u \|D_0(1)^\dagger e^{sH_+(1)}w\|^2\,ds .
$$

The integrand is continuous. Since $u>0$, differentiating the
vanishing vector at $s=0$ shows that $w$ is orthogonal to every
column of $H_+(1)^kD_0(1)$ for all integers $k\ge0$.

To count the columns, split each time slice into eigenspaces of
$\gamma_3$, in the order $-1,+1$. This gives $N$ successive blocks
of size $6N^3$. The range of $D_0(1)$ is the first block. Identify
the two spin spaces on each slice by $\gamma_5$.
By [the time hops](reflection.md#the-entry-and-exit-channels) the
block from $+1$ on one slice to $-1$ on the next is $-1$ in these
coordinates. Within one slice the terms $\gamma_5\gamma_j$ for
spatial $j$ commute with $\gamma_3$. Only the scalar Wilson term
multiplied by $\gamma_5$ crosses between spin spaces there.
The resulting off-diagonal block is

$$
3-\frac12\sum_{\substack{j=0,1,2\\\text{spatial axes}}}(T_j+T_j^\dagger).
$$

Here $T_j$ is the spatial shift with its antiperiodic sign. On a
free momentum $p$ the eigenvalue is
$\sum_{\substack{j=0,1,2\\\text{spatial axes}}}(1-\cos p_j)>0$,
since each $p_j$ is an odd multiple of $\pi/N$ modulo $2\pi$.
There is also a [proof without Fourier coordinates](../formal/overlay/Paper/Spatial.lean).
For a unitary free shift $T$ one has

$$
1-\tfrac12(T+T^\dagger)=\tfrac12(1-T)^\dagger(1-T).
$$

A vector fixed by $T$ is fixed by $T^N=-1$, hence zero. This gives
strict positivity on the full space and on every injectively
embedded slice and spin space.
Thus every successive lower off-diagonal block is invertible.
For $N=2$ there is one matter slice and just this spatial block.
Both temporal hops cross a boundary.

The interior matrix is block tridiagonal. Applying its $k$th power
to the first block cannot pass block $k+1$, and the component in
block $k+1$ is the ordered product of the first $k$ lower
off-diagonal blocks, the last on the left. For $k=0,\ldots,N-1$
these columns form a block upper triangular matrix with invertible
diagonal. They span the half, so $w=0$.

The [Lean proof](../formal/overlay/Paper/Entry.lean) works with
the adjoint rows. At an interior time $t$ the first block of
$H_+(1)^k e^{tH_+(1)} w$ vanishes for each $k$. The equation on
block one for power $k+1$ then kills block two for power $k$.
Repeating through all $N$ blocks gives $e^{tH_+(1)}w=0$.
This exponential is invertible.

Continuity gives $\det K(V,W)>0$ throughout a neighborhood of the
identity pair. All plaquette weights are positive on a possibly
smaller open neighborhood of the identity in boundary and interior
links. Product Haar measure gives it positive measure. The displayed
lower bound is therefore strictly positive for every real $m\ne0$.

The integral multiplying $|m|^{3N^4}$ depends on $u,N,\beta$ and
the cutoff. This proof gives no uniform lower bound on a
**compensated** vacuum along the flow. It allows division at any
finite positive time after choosing a real mass. One can therefore
[cancel both one-point functions](auxiliary-mass.md) with a single
exponentially small negative mass. The [running mass](reflection.md#inputs-still-needed-in-step-5)
and the comparison of other physical readings remain open.

[The gauge integral theorem](../formal/overlay/Paper/EntryGauge.lean)
uses the article's Wilson weight. Its two row maps read the boundary
from the half, so in the notation above they are
$D_0(V)^\dagger e^{sH_+(V)}$ and $D_0(W)^\dagger e^{sH_+(W)}$.
The theorem requires their continuity, the two pairing identities
and the stated agreement and block conditions at identity links.
Identifying these maps in the Wilson spin basis and extracting
the determinant from the ordered exterior evolution are written steps.

[Exact checks](check_auxiliary.py) compare 48 pair occupations
and 15 massive Pfaffians. A four-slot example with a non-Hermitian
mixed matrix checks the determinant and the $1/4!$ factor for all
16 channel lists. The spatial check uses one antiperiodic momentum
on each of the sides 2, 4 and 6. It includes noncommuting temporal
transports as an algebraic test, without a plaquette assumption.
