# Products of averaged Wilson pairs in the original signed trace

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14 and C18 at D01–D04. Li Botao, operator. OpenAI Codex
GPT-6 /root, 23 December UTC. Keep [the sequence and
domains (1)](wilson_magnetic_cells_target_dec23.md) and
[the layer estimates (1)–(5)](wilson_magnetic_layer_dec23.md).

## 1. A pair as a three-slice insertion

Use the intervals $\sigma$, length $s$, and parameter $J$
of layer §1 at fixed $x$. For two arbitrary oriented
planes $p,q$ define the invariant insertion
$$
        Q_x=\frac1{3J}\sum_{\sigma\ {\rm intervals}}
                     u_\sigma X_{p,\sigma}\cdot X_{q,\sigma},
                           \qquad |u_\sigma|\le1 .
$$
Let $\mathcal B_x$ be its actual operator between kinetic
midpoints enclosing the three slices $x-1,x,x+1$ in
$x$ transfer, leaving every other factor in these slices
as in the original integral. It replaces $T^3$ on neutral
inputs. Then
$$
             \boxed{\|\mathcal B_x\|_{L/3}\le C\tau^6 .}           \tag{1}
$$
All six planes and all coincidences within the two
clovers are allowed. We keep the original orientations
by putting $x$ first where it occurs and including any
resulting signs. It suffices to work in a disjoint class
of the layer proof with the same $J$, and one real unit
root direction $n$ on both fields. Sum the resulting
products over the three orthonormal directions for the
dot. The sum is taken before using the invariance of the
whole block.

At the center fix the two crossing arrays of $x$ links
to identity by independent gauge rotations of the neighbors
and the adjoining exterior. Equivalently use neutral
inputs at the outer cuts and successively integrate the
crossing rotations after conjugating all intervening
variables including the Fock vectors. There is no
holonomy constraint on these two links. The central
directions are held at the central array. For plane
$p=xi$ use $D_{p,\sigma}$ of layer §3. Write $K_\pm$
for the neighboring kinetic kernels with the center as
first argument and use $Y_{p,\sigma}=n\cdot X_{p,\sigma}$.
By [spatial square (3)](wilson_spatial_square_dec23.md),
$$
                2\sqrt\beta\,Y_{p,\sigma}
                  =D_{p,\sigma}\log K_+
                     -D_{p,\sigma}\log K_- .                       \tag{2}
$$
There is no spatial derivative in the definition of
$Y_{p,\sigma}$ for a plane inside the layer.

## 2. The three types of terms

For a family of maps $A_\sigma$ from a single input to a
common output use the column with components $A_\sigma$
in the orthogonal direct sum. Its squared Schatten $2L$
norm is $\|\sum_\sigma A_\sigma^\dagger A_\sigma\|_L$.
By layer (2),(4) the columns
$$
 \left(\frac{Y_{p,\sigma}G}{\sqrt J}\right)_\sigma
           \quad(p\ \text{inside}),\qquad
 \left(\frac{D_{p,\sigma}G}{\sqrt{\beta J}}\right)_\sigma
           \quad(p\ \text{crossing})
$$
have $2L$ norms at most $C\tau$. We always keep the
given $u_\sigma$ as a diagonal contraction between the
columns.

If both labels are inside, the center is the ordinary
$G^\dagger Y_{p,\sigma}Y_{q,\sigma} G$.
If just $p$ crosses, use (2) on the two adjacent kinetic
halves. The center for this interval is, with the order
toward $K_+$ on the right,
$$
 \frac{G^\dagger Y_{q,\sigma}(D_{p,\sigma}G)
              -(D_{p,\sigma}G)^\dagger Y_{q,\sigma}G}{2\sqrt\beta}.
$$
Here $(DG)^\dagger$ means the adjoint of the kernel
already differentiated on its output. Indeed at fixed
neighbor arrays the kinetic numerator is
$$
   Y_{q,\sigma}\,[K_- D_{p,\sigma} K_+
                           -(D_{p,\sigma} K_-) K_+] .
$$
Split each kernel at its midpoint and differentiate
only its central argument. In converting the central
halves to $G$ the two first derivatives of $\ell/2$
cancel pointwise. No integration by parts is made in
this case. Thus even when the changed bonds occur in
$Y_{q,\sigma}$, that multiplication is never differentiated.

If both cross, take $D=D_{p,\sigma}+D_{q,\sigma}$ and
$D=D_{p,\sigma}-D_{q,\sigma}$ and subtract the corresponding
squares with a factor $1/4$. They use the same
$n$, time paths and interval, with a possible sign.
The resulting flow of derivative $D$ is the two-sided
one of spatial square §2. If it moves the time prefixes,
each transported direction is unchanged under their
common-axis rotations. Explicitly each prefix is left
multiplied by a rotation about $n$, so its conjugation
of the root generator stays fixed. Both fields therefore
have unchanged transported generators on the flow. Each
second derivative uses the full
$D_{p,\sigma}^2+D_{q,\sigma}^2
 \pm(D_{p,\sigma}D_{q,\sigma}+D_{q,\sigma}D_{p,\sigma})$,
also for both log Hessians. With the denominator $4\beta$
from (2), the part using derivatives of full kernels has
center
$$
 \begin{aligned}
  &(D^2G)^\dagger G+G^\dagger D^2G
              -2(DG)^\dagger DG-G^\dagger(D^2\ell)G\\
  &\hspace{20mm}= -4(DG)^\dagger DG-G^\dagger(D^2\ell)G .           \tag{3}
 \end{aligned}
$$
Indeed differentiate on the central side of each kinetic
half. Inserting $e^{-\ell/2}G$ in place of the lifted half
cancels the mixed first derivatives and squared derivatives
of $\ell$ and gives the displayed scalar correction.
The second line is skew integration by parts in the real
output array, between **arbitrary** kinetic inputs. The
integrals also include the auxiliary links. The Fock part
of the lift is independent of the varied array. The
argument is the bilinear version of spatial square (4).
It does not require moving $D$ through a projection on
a free color. In these central computations both adjacent
kinetic midpoints have neutral inputs from their real
unmarked exterior halves, which intertwine the site action.
The remaining two log-kernel Hessians are treated below.

For the first term on the second line of (3) polarize
and apply the column bounds separately on the two
directions. The bound also follows by adding their two
columns before taking the norm. For the second term
$\|D^2\ell\|_\infty\le C\beta$ by spatial square §4
for each indicated combination at unit counting norm.
Thus the weighted centers so far cost $C\tau^2$ in
Schatten $L$. The unmarked neighbor layers give the
remaining $\tau^4$ by Hölder.

### Both log-kernel Hessians

For each square the two terms still required are
$$
            -\frac{D^2\log K_-+D^2\log K_+}{4\beta} .
$$
On a changed bond $e$ split the differentiated fundamental
trace into its central and neighboring parts in the gauge
above. With the endpoint lengths $d_e$ of spatial square
(2), the sum of products of multiplier norms is at most
$C d_e^2$ after the displayed division. The at most two
derivatives of the link exponentials keep the directions
at the original real array. Their coefficients are bounded
also on the temporal path bonds. The neighbor contributes
just an unscaled link or inverse. Thus the sum over bonds
is bounded for each interval since $\sum_e d_e^2\le C$.
For precision put $G_*=WK^{1/2}$ and denote the two
separated scalar multiplications by $M_0,M_+$ in the
outgoing case. Orient the displayed product from
$x-1$ to $x+1$ in written order. Each term is
$$
 P_0(G_*^\dagger G_*)(G_*^\dagger M_0 G_*)
                 (G_*^\dagger M_+ G_*)P_0 .
$$
The incoming case puts the neighboring multiplier at
$x-1$ instead. Indeed the crossing rotations were removed
from the two open transitions, including the fundamental
matrices on their links, by changing the two neighbor
arguments and their Fock frames. The exterior input and
output are invariant, so the changes at those ends act
as identity. Splitting the remaining two-dimensional
matrix trace at these fixed crossing links uses a fixed
number of entries, already counted in $C d_e^2$. A
neutral projection on the interior cut separating those
entries is not used. Each of the six unrestricted halves
has norm at most $2\tau$ by layer (1). Hölder gives
$C\tau^6$ per interval and
$\sum_\sigma |u_\sigma|/J\le C_0$. Polarization of
these exact corrections completes (1), with no dropped
common-transition term.

## 3. The volume and time averages needed in a reflected word

Take boundedly many factors of the type
$$
 Q=\frac{s}{3b^4}
       \sum_{x,\sigma\ {\rm layers,\ intervals}}
                 u_{x,\sigma} X_{p,\sigma}\cdot X_{q,\sigma},      \tag{4}
$$
with the labels allowed to differ between factors. Each
uses at most $C_0 b$ consecutive $x$ sites and at most
$C_0 b^3/s$ intervals per $x$. Take the supports in a
fixed multiple of the physical test box, including time
reflections and translations there. At fixed cutoff the
individual weights have modulus at most one. Within each
factor choose a single $s=d$ or $1$ and the interval grid
as in layer §1. Then
$$
            \boxed{\left|\left\langle
                       Q_1\cdots Q_r\right\rangle\right|\le C_r .}   \tag{5}
$$
Independent $x$-coordinate restrictions across factors
are allowed, as are joint restrictions depending just
on their $x$ positions. The latter are imposed in the
summation of the product, before absolute values of
the integrated words.

Indeed fix distinct $x$ layers mutually at distance at
least four. Use (1) with $J=b^3/s\ge N^2$ and the
original neutral powers between them, with the parity
seam outside. Schatten Hölder costs $C^r Z_2/Z_1\le2C^r$
before the $x$ counting factors $1/b$. The lengths used
are three per insertion and all the remaining neutral
steps on this **same** circle. There is one vacuum
division. If any two layers are closer, lose one free
$x$ choice. Each expanded product of $2r$ original
clovers and the fixed number of temporal lines costs
$C_r\beta^r$ in the physical integral by
[strips (1)](wilson_cell_strips_dec22.md), blob
**8b1b08810f3ba71ff450245649eeb9fdb91e2af6**, with no
selected segment. Indeed split a leaf into its four
bounded single-link entries and leave the straight
transports intact. This estimate allows overlaps. The
two time sums with $1/s$ now cost $s$ per interval, so
all these close layers cost at most $C_r(\beta d)^r/b$,
which vanishes. This proves (5). In particular the
same estimate applies when one half is the reflected
product of an **independent copy** of the positions in
the other half, with the appropriate time reflection
sign on each electric field. There is no assertion of
factorization yet.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
