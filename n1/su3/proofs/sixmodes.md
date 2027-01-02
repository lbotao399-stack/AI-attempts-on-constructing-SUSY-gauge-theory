# Six missing complex directions in the magnetic comparison

OpenAI Codex, 2027-01-01. We use [the reduced inverse §§1–5](../../research/mass_gap_20261227/gap_twisted_band_dec27.md)
on the P bundle of [magnetic §1](magnetic.md). The
letter weight in the first calculation is chosen
above the fixed constants in §3 below. All large
size requirements are imposed after the fixed ratio
and letter weight. Coordinates on the smooth torus
are scaled to side one.

## 1. The smooth operator

Start with the flat projective bundle given by $U,V$
of magnetic. In a ball of radius $2R<1/4$ missing
the seams, clutch by a degree-one map into the
upper $SU(2)$ block. Explicitly with $u=x/|x|$
in unit quaternions about its center and $r=|x|$
use the two potentials
\[
    \frac{r^2}{r^2+\rho^2}u^{-1}du,\qquad
           -\frac{\rho^2}{r^2+\rho^2}(du)u^{-1}.
\]
The first is smooth at zero by writing the imaginary
part of $\bar x\,dx$. The gauge change by $u$ gives
the second. Switch frames on an annulus strictly
inside $R$ and multiply the second by a smooth cutoff
from 1 to 0 between $R$ and $2R$. Glue to the initial
flat connection. This changes no magnetic period.
For the uncut curvature write $f=r^2/(r^2+\rho^2)$,
$\sigma=u^{-1}du$. Then
$F=f' dr\wedge\sigma+(f^2-f)\sigma\wedge\sigma$.
The imaginary quaternion components of $r\sigma$
are orthonormal angular coframes, and
$r f'=2 f(1-f)$. Thus just one duality occurs
before cutoff. The opposite component on the
cutoff annulus has sup norm $O_R(\rho^2)$.
In units of flux §5 the change of index has
absolute value six. In fact the fundamental
curvature integral has absolute value one in
$8\pi^2$ units. Integrating the Chern form on
the two trivializations gives the winding integral
$\int\operatorname{tr}\sigma^3/(24\pi^2)$ up to
orientation, of modulus one by the quaternion
multiplication table and unit three-sphere volume
$2\pi^2$. On traceless matrices the trace of
two commutators as linear operators is
$6\operatorname{tr}XY$ for traceless $X,Y$,
by expanding left and right actions. This also
follows on restriction to the block from an
adjoint triplet, two doublets and one singlet.
The exterior curvature is zero. Use the smooth
spin index formula of flux §5 on the true adjoint
bundle and reflect axis three if necessary so
the index is $+6$ with our $\Gamma$.

There is a lower bound on covariant gradient
independent of small $\rho$. On a cylinder of volume
$s_0>0$ consisting of the first two circles times a
rectangle missing the projection of the ball, every
adjoint mode has one momentum at least $2\pi/3$
in absolute value by magnetic §1. Thus
$\|v\|_{2,\rm cyl}\le3\|\nabla v\|_2/(2\pi)$.
Scalar Poincaré on $|v|$ with $|d|v||\le|\nabla v|$
bounds its fluctuation by $\|\nabla v\|_2/(2\pi)$.
The mean is therefore at most
$4\|\nabla v\|_2/(2\pi\sqrt{s_0})$.
In the Weyl block seeing only the small curvature
component, the squared Dirac norm is at least
$\|\nabla v\|_2^2-C_R\rho^2\|v\|_2^2$ by the
Clifford square. Fix $\rho$ making this at least
half the gradient square. By the index the kernel
has precisely six complex sections, all plus.
The argument would fail for commuting diagonal
holonomies with a parallel traceless colour outside
the ball.

Sample the edge transports on a mesh of side $n$
in the covering frames, using the lifted clutching
map to switch charts at vertices, and translate by
constant seam conjugations. Small plaquettes in a
common chart telescope all vertex changes and have
chord $O(n^{-2})$ by the curvature bound. The
same bound holds under arbitrary chord perturbations
of at most $n^{-4}$ on each link. These are actual
P links since the two translations commute on
conjugated matrices.

## 2. Terminal projection

On this patch assume the weak tests pass, as verified
in [triple §1](triple.md). With $M=L^N$, $N\ge1$,
use the smooth auxiliary band $H=P_M$ of bands §1,
not the original Wilson projector. Let $C_0$ be the
stationary graph from its range to the complement,
$F$ the projection onto $(1+C_0)\operatorname{ran}H$.
In absolute row and column sums, uniformly in depth,
\[
    \|C_0\|+\|F-H\|\le C_L n^{-2}.
\]
Indeed the stationary terms have at least one
curvature or a recorded winding of cost $C_L e^{-c_L n}$
by stationary §3. Invert the Gram $1+C_0^* C_0$
on the range by its series. The transported free
projection differs from $H$ by $O(n^{-2})$ with
an exponential reserve by the swap bound of bands.
The link perturbation costs $O(n^{-4})$ by its
first path moment. All projections are quaternionic.

Put $D_F=P_+F+P_-(1-F)$ and let $J_n v$ denote the
site samples $n^{-2}v(o/n)$ of a smooth section.
From bands §1, $M\theta_M=1$, the free symbol of
$D_F$ is zero at the origin with linear part
$i\gamma\cdot p/2$, and its singular values are
$\ge c|p|$ on the centered cube. Thus
\[
 \begin{split}
  D_F J_n v&=(2n)^{-1}J_n(\gamma\cdot\nabla v)+O_{L,v}(n^{-2}),\\
  \|\nabla_{\rm lat}(\chi v_n)\|_2
       &\le C(\|D_F v_n\|_2+n^{-1}\|v_n\|_2).
 \end{split}                                                       \tag{1}
\]
The first estimate in norm follows by Taylor on
each transported path, paying its squared length.
Use also its adjoint version. In the second use
a fixed chart cutoff on arbitrary lattice columns,
extending by zero in that frame. Commuting it through
the kernel and dropping chart transports cost $C/n$
by the first moment, with exponentially small tails
outside the chart. Apply the free bound by Plancherel
to the unscaled forward differences. The constant
can be fixed before $L$ since the $C_L n^{-2}$ term
is below $1/n$ after delay.

For unit $v_n$ with $n\|D_F v_n\|$ bounded, (1) gives
strongly convergent subsequences of the rescaled
step functions $n^2 v_n$ in local $L^2$. Indeed the
multilinear interpolations have bounded first
Sobolev norms with step error $O(1/n)$. Patch by
smooth transitions. If $n\|D_Fv_n\|\to0$, the
adjoint test puts the limit in the smooth kernel.
Consequently minus spin and the seventh singular
value have lower bound $c/n$, by orthogonality of
limits. The constant can be chosen from the smooth
spectral gap by weak lower semicontinuity in the
adjoint test. The six plus samples have ratios
$\le C_L n^{-2}$. The operator is normal by its
unitary formula and its squared singular blocks
are $P_+FP_+$ and $P_-(1-F)P_-$. An eigenvalue
$0<b<1$ in the first also occurs in the second
by applying $P_-F$, with norm ratio $\sqrt{b(1-b)}$.
Thus the six small values are exactly zero,
\[
  E=\operatorname{ran}P_+\cap\ker F,\qquad
  P_+:\operatorname{ran}F\ \simeq\ \operatorname{ran}P_+\ominus E .
\]

## 3. Relative estimates

For $v_n\perp E$, (1) and Fourier Cauchy–Schwarz
give $\|v_n\|_\infty\le C\|D_Fv_n\|_2$, since
$\int_{[-\pi,\pi]^4}|\sin(p/2)|^{-2}dp<\infty$
and the cutoffs cover the torus. Thus projecting
the six orthonormal smooth paired zero sections
$v$ into $E$ and correcting their Gram gives a
paired isometry $E_n$ with
\[
 \|E_n-J_n v\|_2\le C_L/n,\qquad
                    \sup_o\|E_n(o)\|\le C_L n^{-2}.
\]
Use the lower bound and the sup estimate on the
discarded projection, then the Riemann sum Gram
error. Let $X$ be the minus graph over the plus
complement, zero on $E$ and minus. By the same
two projection blocks,
$\|u\|^2+\|Xu\|^2=\||D_F|^{-1}u\|^2$ on that
complement and the corresponding formula holds
on minus with $X^*$. The reduced inverse is
bounded from site $\ell^1$ to $\ell^2$ by duality
from the sup estimate. In particular $X,X^*$
cost at most $C$ on unit coordinates.

For $T=\bigwedge(1+X)$ one now has
\[
 \bigwedge(1+C_0)\Psi_H=A(U)T\Omega_{+\ominus E},
 \qquad A(U)\ge (c/n)^{16n^4-6}>0 .
\]
The coefficient is the determinant of the plus
projection of the displaced occupied columns in
paired bases. It is positive by the quaternionic
orientation, with each singular value at least
$c/n$. The plus bra is fixed by $T$.
On conjugating a product of $k$ projected coordinate
slots by $T^{-1}(\cdot)T$ the arguments become
$1-X$ on creations and $1+X^*$ on removals,
costing $C_*$ per slot by the absolute sums of $H$.
A creation in $E$ costs $C_L n^{-2}$ since $P_E X=0$.
There must be at least six such creations, even
with removals. Expand over the choices and take
the gain on six only. This gives the bound
\[
   |\langle\Omega,W\bigwedge(1+C_0)\Psi_H\rangle|
                \le C_L A(U)n^{-12}(2+2C_*)^k .                   \tag{2}
\]
Use $h>2+2C_*$, with $C_*$ fixed before the ratio.
For precisely six slots every one must be a creation
in $E$, read by $E_n^*(1-H)$. Its difference from
$E_n^*$ in operator norm is at most $C_L n^{-2}$
by $F E_n=0$. No normalization by the zero vacuum
value on this patch occurs.
