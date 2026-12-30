# The kinetic operator seen after imposing the old rows

Use [Pairs (1)](pairs.md) at $p_I>0$. All norms are in
counting units. Both the original kernel and the unit space
are allowed. Use $U=U_I$, $A_I=G^{-1}UK$ and
$\alpha_I=1+\|U\|\|A_I\|_{\rm HS}$.

## 1. A graph on the full space

Say that $x,z$ obey the compressed equation if

$$
       Ux=0,\qquad Dx=(1-D)(z+U^\dagger w)
                  \quad\text{for some }w.                        \tag{1}
$$

This is a relation in the full space. To identify it, let
$S$ be the orthogonal complement of the height-one space.
Every solution has $x\in S$ by projection to height one.
On $S$ put $T=D(1-D)^{-1}$, a skew-adjoint matrix by
the circle. Let $C_I$ be orthogonal projection onto
$S\cap\ker U$. Equation (1) is equivalent to

$$
         C_I x=x,\qquad C_I T x=C_I z .
$$

Indeed the orthogonal complement of $S\cap\ker U$ in $S$
is the range of the projection of $U^\dagger$ into $S$.
In particular $\operatorname{Re}\langle x,z\rangle=0$ and
the minimum norm choice of $z$ is $C_I T x$.
[Compression](Compression.lean) proves the orthogonality
directly on the full space. For $v=z+U^\dagger w$ one has
$D(x+v)=v$ and
$\operatorname{Re}\langle x+v,v\rangle=\|v\|^2$ by the
circle. No inverse of $1-D$ is needed.

Set $y=mx+z$. Then (1) is equivalent to the corresponding
massive constraint

$$
       Ux=0,\qquad D_m x=(1-D)(y+U^\dagger w).
$$

It is in turn equivalent to $x=K_I y$. To solve, multiply
by $D_m^{-1}$, apply $U$ and take $w=-G^{-1}UK y$.
This proves both directions, with $K_I$ zero on height one.
Thus on $S\cap\ker U$ the conditioned covariance is the
resolvent of the compression of $T$ there, extended by zero
on its complement. Also

$$
 \|y\|^2=m^2\|x\|^2+\|z\|^2,\qquad
 \|Dx\|\le\alpha_I\|y\|.                                         \tag{2}
$$

For the norm estimate use $K_I=K(1-U^\dagger A_I)$,
$\|DK\|\le1$ and the Hilbert–Schmidt estimate for $A_I$.
See [Equation](Equation.lean), [Graph](Graph.lean),
[RealGraph](RealGraph.lean) and [MassShift](MassShift.lean).

Call $x$ low at squared kinetic threshold $\lambda$ if
(1) holds for some $z$ with
$\|z\|^2\le\lambda\|x\|^2$. This is `kineticLow`.
It includes the entire compressed spectral plane for
$|C_I T C_I|\le\sqrt\lambda$ on the constrained space
and every subspace satisfying the same Rayleigh bound.
The zero extension outside that space contributes no
spurious vectors. By (2) this definition agrees with
the massive source bound at $m^2+\lambda$.

## 2. Two different observer inputs

Let $B$ be a linear observation of the original field and
$Q=(B B^\dagger)^{+1/2}B$, using the Moore–Penrose inverse
square root. Write $P=Q^\dagger Q$ and $E$ for the whole
original low projector at height $h>0$. The hypotheses on
this one $B$ are

$$
 \begin{aligned}
 EPE&\ge(1-\varepsilon)E,\\
 Qv=0&\ \Longrightarrow\
       \|Dv\|^2\ge(1-\varepsilon)h^2\|v\|^2.                       \tag{3}
 \end{aligned}
$$

For $0\le\varepsilon<1$ the first implies the second since
$\|(1-P)E\|\le\sqrt\varepsilon$. The distinction matters
when only a gap is known. The angle conclusion below uses
the first input. The hidden-vector and rank bounds need
only the second.

For any $x$, split at $E$ to obtain
$h\|(1-P)x\|\le h\sqrt\varepsilon\|x\|+\|Dx\|$.
If $\alpha_I\le t$ and $x$ is low at $\lambda$, squaring
and applying (2) gives

$$
 h^2\|Q x\|^2\ge
     ((1-2\varepsilon)h^2-2t^2(m^2+\lambda))\|x\|^2.              \tag{4}
$$

For any solution of (1) with $Qx=0$, the second hypothesis
of (3) and (2) give separately

$$
       t^2\|z\|^2\ge ((1-\varepsilon)h^2-t^2m^2)\|x\|^2.           \tag{5}
$$

See [Angle](Angle.lean) and [Seen](Seen.lean). The two
thresholds are intentionally different. We also obtain a
mean bound without choosing $t$. For each positive tag
let $v_I$ be at most the largest invisible norm
$h\|(1-P)x\|$ on unit vectors low at $\lambda\ge0$,
and zero if no such vector exists. Take $v_I\ge0$.
The maximum is attained by the compressed description in §1.
[Deficit](Deficit.lean) and [Conclusion](Conclusion.lean)
give

$$
 m\sum_{|I|\in b}p_I v_I^2\le
   2\varepsilon h^2 m F_b+
   2(m^2+\lambda)(2m F_b+4R^2l F_{\bar b}).                         \tag{6}
$$

Indeed (4) can use $t=\alpha_I$ before summing.
This estimate holds simultaneously on a good history,
including tags with individually very small $p_I$.

## 3. The dimension reserved by the occupied block

Suppose $\ker B\subseteq\ker U$. For example $U$ consists
of rows from an earlier retained product through $B$.
Let $V$ be any subspace low at $\lambda$. If
$t^2(m^2+\lambda)<(1-\varepsilon)h^2$ then

$$
              \dim_{\mathbb C}V+2|I|\le\operatorname{rank} B.     \tag{7}
$$

By (5), $B$ is injective on $V$.
A right inverse for $U$ is $L=K U^\dagger G^{-1}$.
Map $V\oplus\mathbb C^{2|I|}$ to the range of $B$ by
$(x,a)\mapsto B(x+La)$. If this vanishes, apply the
kernel inclusion and $Ux=0$ to get $a=0$. Then $x=0$.
See [Place](Place.lean) and [Room](Room.lean). No estimate
on the norm of this right inverse is used for counting.

## 4. Checks on loss and equality

The [rational tests](check_exact.py) include a single
quaternionic quartet with $0<c<1$, $s^2=1-c^2$ and
$D=c^2+csJ_0$ with $J_0$ a chirality-exchanging
skew unitary. Occupy its positive pair. Then
$p_I=m/(m^2+(c/s)^2)$, $K_I$ is $1/m$ on the negative pair
and zero on the positive one. The original $D$ is invertible
but the compression has a two-dimensional kernel.
The squared Hilbert–Schmidt norm of $D K_I$ is $2c^2/m^2$.
A pointwise uniform kinetic bound through such an occupation
cannot be assumed.

Other checks use four quartets of heights $0,c,3/5,1$
with $c=2n/(1+n^2)$ and $n=31,61,101$. Observe the zero
block exactly and on each coordinate of the second block
read its value plus $r$ times the third. Redundant rows
make the output Gram singular. At $h=1/2$ the low angle
loss is exactly $r^2/(1+r^2)$. The hidden ratio is at
least $(3/5)^2/(1+r^2)>h^2$ for $0\le r\le1/4$.
With $n=101$, $r=1/4$, no old pairs and $m\le1/101$,
using $\varepsilon=1/50$ from just the second line of
(3) would give a false (4) at $\lambda=c^2/(1-c^2)$.
With the actual angle the test checks (4) on the whole
low plane. Occupying any subset of the two zero pairs
leaves $8-2|I|$ low directions and (7) is exact.
