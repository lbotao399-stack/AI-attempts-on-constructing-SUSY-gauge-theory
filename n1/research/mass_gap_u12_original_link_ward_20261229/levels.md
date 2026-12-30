# Whole singular spaces on the original links

[Results](README.md) · [Source conventions](word.md) · [Sharp tests](measurement.md)

## 1. Massive and centred inverse

Fix any admitted draw and put

$$
 H=\Gamma D,\qquad Q=\Gamma(1-D),\qquad
 B=H^2,\qquad K=(1-D)Z^{-1}.
$$

The actual axial identities give self-adjoint $H,Q$, $HQ+QH=0$
and $B+Q^2=1$. Thus $B=D^\dagger D$, $0\le B\le 1$,
$\Gamma=H+Q$ and $B$ commutes with both $\Gamma$ and $D$.
In particular

$$
 \Gamma Z=H+mQ,\qquad
 Z^\dagger Z=B+m^2(1-B),\qquad
 Z^{-1}=1+(1-m)K.
$$

The last identity uses $m>0$. Multiplying by $Z^\dagger$ on the
left and $Z$ on the right gives
$K+K^\dagger=2mK^\dagger K$. The analogous identity with
$KK^\dagger$ holds as well. See [SeaPlane](SeaPlane.lean),
[SeaPropagator](SeaPropagator.lean) and [SeaAdjoint](SeaAdjoint.lean).

## 2. No choice inside a collision

Write $E_x$ for the orthogonal projector onto the kernel of $B-x1$,
zero if the kernel vanishes. The [finite resolution](SeaGrid.lean)
is obtained by collecting every equal value in a Hermitian
diagonalization. Its [uniqueness and transport](SeaProjection.lean)
use the characterizing kernel and image identities. Every map
intertwining two such matrices also intertwines their level
projectors. Applying this to the [actual operators](SeaActual.lean)
gives commutation with $D,\Gamma,Q,Z,K$ and

$$
 E_x^T C=C E_x,\qquad E_x(-C)=(-C) E_x^T .
$$

Here the charge pairing is bilinear. Replacing its transpose by
an adjoint would invalidate this step. For $G=1,K,Z^{-1}$ let

$$
 e_x(G;u,v)=u E_x G(-C) v^T.
$$

Each entry is skew in $u,v$. An additional projection $E_y$ on $v$
yields zero for $x\ne y$ and the same entry for $x=y$.
[`charge_mask`](SeaResolved.lean) proves the reduction with a joint
complex multiplier $w(x,y)$, including arbitrary diagonals. Summing
over one index $x$ recovers the entire entry. This diagonal reduction
is internal to **one pair**. Entries of different pairs retain
independent sums over levels.

## 3. A common sharp bound with or without a fine contact

For $0<m\le 1$ and $x\in[0,1]$, set
$d(x)=\sqrt{x+m^2(1-x)}$, so $m\le d(x)\le1$. On the entire space
at $x$ the inverse has squared norm factor $1/d(x)^2$ and the
centred inverse has factor $(1-x)/d(x)^2$. This follows by
multiplication on that space, see [SeaResolvent](SeaResolvent.lean).
In particular there is no division by $x$.

Let $\epsilon$ be the prescribed decision to mark the fine unit
term on this ordered pair and write

$$
 M_x(u,v)=(1-m)e_x(K;u,v)+\epsilon e_x(1;u,v).
$$

With the fine term this is exactly $e_x(Z^{-1};u,v)$. Without it
one can use $(1-m)\sqrt{1-x}\le 1$. Since $-C$ is an isometry,
[`marked_cost`](SeaMarked.lean) gives in both cases

$$
 d(x)|M_x(u,v)|\le \|u E_x\|_2\|v E_x\|_2.
$$

The norms here use counting measure. For positive $a,b$ with
$ab|w(x)|\le d(x)$ on the grid, Cauchy–Schwarz and orthogonal
resolution yield

$$
 \sum_x |w(x)M_x(u,v)|\le (ab)^{-1}\|u\|_2\|v\|_2,\qquad
 \sum_x |M_x(u,v)|\le m^{-1}\|u\|_2\|v\|_2 .
$$

There is no factor from the number of levels or their multiplicities.
The estimate includes $m=1$, when $d$ is constant. In that case
we still use the original $B$ grid.

## 4. The signed positive pair

For a chiral row $u$ of sign $\sigma$, the supplied partner
$\tilde u$ satisfies $(-C)\tilde u^T=\sigma u^\dagger$.
The relation $K^\dagger\Gamma=\Gamma K$ makes the diagonal of
$KE_x$ on that row real. The real part identity above therefore
gives [`paid_atom` and `paid_resolvent`](SeaPaidGrid.lean)

$$
 \sigma e_x(K;u,\tilde u)
   =m\|uK E_x\|_2^2
   =\frac{m(1-x)}{d(x)^2}\|uE_x\|_2^2 .
$$

At $x=0$ this costs exactly $1/m$ times the squared projected norm.
At $x=1$ the centred term is zero and the raw unit term can survive.
Summing yields the positive reading used in the
[comparison estimate](comparison.md). The formula does not assert
either suppression of the kernel in the sea or uniform decay of
this reading along a sequence of masses.
