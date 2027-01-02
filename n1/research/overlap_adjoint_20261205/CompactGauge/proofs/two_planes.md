# The projected pairing in two coordinate directions

## The quarter turn on its domain

For each simple orbit use the reducing space
$\mathcal K_a$ from (6) of [the cone proof](one_cone.md).
For the central sector use the subspace there of
invariant free currents and stress. In either
case write $P_a$ for the orthogonal projection
from the polynomial space $\mathcal H_a$. We
apply the [two-plane argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/quadrants.md)
to each of these spaces separately.

With normal $a$ realize point vectors as
$e_x A$ for $e_x(E,p)=\exp(-x_a E-i x_\perp\cdot p)$
in the positive matrix measure
[just obtained](one_rotation.md). Include the vacuum
as a constant label. These vectors span densely
even in the full matrix measure realization. Indeed
a perpendicular vector gives zero Fourier–Laplace
transforms against every label. Use positive heat
damping to get finite measures by Cauchy–Schwarz,
then Fourier uniqueness in $p$ and Laplace
uniqueness in $E$.

For perpendicular oriented normal $b$ let $R_z$
send $(t,s)=(x_a,x_b)$ to
$(t\cos z+s\sin z,-t\sin z+s\cos z)$, with the
continuous spin lift. Its quarter turn gives
the unitary $V:\mathcal K_b\to\mathcal K_a$
by signed covariance, including reflection.
On $\mathcal K_a$ put
$$
 U(\lambda)(e_x A)=
      e_{R_{-i\lambda}x}D(R_{-i\lambda})A .
$$
The heat margin remains strictly positive and
(2) of [the rotation calculation](one_rotation.md)
makes this an isometry by changing the integration
momentum. The inverse has opposite parameter,
by the same action on spectral functions.
The vacuum is fixed. Heat domination gives
strong continuity on the generators, hence on
the closure. Write $U(\lambda)=e^{i\lambda K}$.

Let $t,s>0$. The tube margin at $R_z x$ is
$(t\cos\Re z+s\sin\Re z)e^{-|\Im z|}$ in a strip
about $0\le\Re z\le\pi/2$. Project the holomorphic
vector $e_{R_z x}D(R_z)A$ onto bounded spectral
intervals of $K$. It agrees with the projected
$e^{-zK}e_x A$ first for imaginary $z$, hence
on the strip. Removing the spectral cuts proves
$$
      B[A(x)]_a=V[A(x)]_b,\qquad B=e^{-\pi K/2}.                   \tag{1}
$$
These vectors have exponential margins beyond
both endpoints.

Together with the vacuum they form a graph core
for $B$. The ordinary density follows by analytic
translation in the $b$ direction with the $a$
margin. For a graph-orthogonal vector $\psi$
and an indicated finite combination $y$ the
function
$$
 \langle\psi,e^{-zK}y\rangle+
                \langle B\psi,e^{-zK}By\rangle
$$
is analytic for small $|\Re z|$. It vanishes
on a real interval by (1) continued to small
rotations keeping the finite list in the quadrant.
It therefore vanishes on the imaginary axis.
The corresponding finite spectral measure is
zero by Fourier uniqueness. On bounded intervals
divide by $1+e^{-\pi k}$ for spectral variable
$k$, then exhaust the line. This gives ordinary
orthogonality to the dense span, so $\psi=0$.

## Completed spectators

For compact words $X,Y$ strictly on the negative
and positive sides use the pairing
$$
 G_a(X,Y)=\langle P_a[\vartheta_a X]_a,P_a[Y]_a\rangle .
$$
All internal completions are included. Moving
the plane in the gap does not affect it since
the projection commutes with heat. If the second
normal $b$ also separates them, translate the
intersection to zero. Write
$$
 x_a=P_a[\vartheta_a X]_a,\quad x_b=V P_b[\vartheta_b X]_b,
 \qquad y_a=P_a[Y]_a,\quad y_b=V P_b[Y]_b .
$$
Take first a one-point $Y$ as in (1).
Both pairings are $\omega(XY)$ since that
projection is the identity. Approximate the
point in norm in the strict halves, using
[the point construction](one_cone.md).
Thus $\langle x_b,B y_a\rangle=\langle x_a,y_a\rangle$
on a core, giving $B x_b=x_a$ by self-adjointness.
Taking now a one-point $X$, its $x_b$ ranges over
the same core by $R_{\pi/2}\vartheta_b$ on the
opposite quadrant. The same test gives $B y_a=y_b$
for arbitrary $Y$. Consequently
$$
                         G_a(X,Y)=G_b(X,Y).                        \tag{2}
$$
The vacuum covers an empty word.

For $X,Y$ inside balls of radius $c$ about zero
continue $G_a(X,T_zY)$ on
$\delta_a(z)=\Re z_a-|\Im z_\perp|>2c$.
Place the two vectors at distance $t/2>c$ from
the plane after reflection, inserting
$e^{-(z_a-t)H_a-i z_\perp\cdot\mathbf P_a}$
between them for $t<\delta_a(z)$. This is
bounded on $\delta_a\ge2c+1$ by fixed translated
norms. The tubes glue by (2). Thus along a
coordinate circle of radius $r$ the Fourier
coefficients cost $C(c'/r)^{|n|}$ by shifting
the angle through $\log(r/c')$ with
$c'>\sqrt2(2c+1)$. Only the cone on $\mathcal K_a$
was used in this argument.

## Decay under projection

For compact $W$ of odd parity take
$G(\vartheta_a W,T_z W)$ with its orientation
chosen in each tube as above. At $\pm r a$ it
equals the two squared projected norms at
$\pm r a/2$ in their respective positive
orientations multiplied by $\pm1$, since
$\vartheta_{-a}\vartheta_a W=-W$ by the spin
reflection line and ordered reversal. Its
Laplacians have the corresponding signs by
$E^2-|p|^2\ge0$. For $m(r)$ half this difference
only odd harmonics remain. Thus $0\le m\le C/r$
and on each of the three circles through this
axis the half-difference of second angular
derivatives is $-m+O(r^{-3})$. Therefore
$$
        m''+3m'/r-3m/r^2\ge-C r^{-5}.
$$
The comparison function
$(A+(C/4)\log r)r^{-3}$ has image $-C r^{-5}$
under this operator. Take $A$ large at the
inner endpoint. The difference tends to zero
and has no positive interior maximum.

For even $W$ the double coordinate reflections
are commuting involutions since the commutator
on spin is parity. Decompose into their finitely
many characters with $\vartheta_j W=\chi_j
\vartheta_4 W$, $\chi_j=\pm1$, $\chi_4=1$.
For $G(\vartheta_4 W,T_z W)$ let $m_j$ denote
the mean at $\pm re_j$. Then $\chi_j m_j$ is
the mean of two decreasing squared projected
norms. Even harmonics give $m_j-m_k=O(r^{-2})$.
The common limit is zero if some sign is negative,
and then all $|m_j|\le C r^{-2}$ by opposite signs.
Otherwise every Laplacian is nonnegative.
On the $j,k$ circle the average second angular
derivative at the $j$ ends equals
$-2(m_j-m_k)+O(r^{-4})$ by frequencies $0,\pm2$.
The displayed differences cancel in the sum $S$
of all four means. Hence $(r^3S')'\ge-Cr^{-3}$
and $r^3 S'\ge-C'$, using the fixed translated
matrix and its derivative at the inner endpoint.
It follows $S-S(\infty)\le C'/(2r^2)$.
Each individual excess is nonnegative. The
estimates also apply to the negative orientations.

With $E_a^0$ denoting the projection on zero
joint momentum in $\mathcal K_a$, the two results
are
$$
 \begin{aligned}
 \|P_a[T_{ra}W]_a\|&\le C_W r^{-3/2}\sqrt{\log r}
                                  &&(W\ \mathrm{odd}),\\
 \|(1-E_a^0)P_a[T_{ra}W]_a\|&\le C_W r^{-1}
                                  &&(W\ \mathrm{even}).
 \end{aligned}                                                     \tag{3}
$$
Here the cone identifies zero energy with zero
joint momentum. Constants are bounded by fixed
compact test seminorms using the positive heat
margins for the inner derivatives. These results
do not require uniqueness of the invariant vector.
