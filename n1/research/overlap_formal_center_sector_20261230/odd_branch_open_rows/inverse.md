# Inverting the actual augmented compression

Use [the physical conventions](README.md), one step from fine
side $Ln$ to coarse side $n$, incoming accumulated width $M=L^r$
with $r\ge0$. Use the **smooth auxiliary** column at this step
on both chiralities as in A/stationary 50–62 and A/integrand
35–58. This is the column behind N (118.12), (119.17).
Use it after any prescribed physical word. The measured box
inside such a word is unchanged.

## 1. Which ends are unprojected

Let $P=P_M(V_f)$ and $H=P_{LM}(U_*)$ be the actual occupied
projections. $H$ here is a coarse projection, distinct from
the Hermitian Wilson operator. At $M=1$ the fine projection
uses the actual positive Wilson sign. Otherwise use A/bands
§3, with coordinate-order averaged transports of the **involution**
before taking its sign. Write
$$
 C=(1-P)G_{s+1}(V_f)P,\quad B=1+C,\quad
 \Pi=P\oplus(1-H),\quad
 A_F x=(x_+,S x_-),\quad A_G z=(S^\dagger z_+,z_-),
 \quad R=(A_F B,\ A_G).
$$
Here $C$ is the stationary graph. The two columns of the
rectangular rule A/determinant (1)–(4) act from
$\mathcal D=F\oplus G$ into $\mathcal O=F_+\oplus G_-$.
At nonzero wave $\zeta$ multiply **both** $S$ and $S^\dagger$
by $e^{\zeta/2}$. Write $\natural$ for taking the adjoint on
the real wave line and continuing, without conjugating the
complex parameter.

Instead of inverting a physical plus projection, linearize both
Gram tests at once. In fixed spaces put
$$
 W=\begin{pmatrix}1-\Pi&\Pi R^\natural\\ R\Pi&0\end{pmatrix},
 \qquad
 W^2=\begin{pmatrix}1-\Pi+\Pi R^\natural R\Pi&0\\
                      0&R\Pi R^\natural\end{pmatrix}.                \tag{1}
$$
This $W$ is local notation for a new block matrix. The diagonal
blocks of its square are exactly A/curvature (4), in reverse
order, with the extension by identity. For real wave, $W$ is
invertible iff $R|_{\operatorname{ran}\Pi}$ is bijective. On
that domain, with $J=(K,T)^t$ its inverse **into the range**,
$$
 W^{-1}=\begin{pmatrix}1-\Pi&J\\J^\natural&0\end{pmatrix},\qquad
 J=\Pi R^\natural(R\Pi R^\natural)^{-1}.                              \tag{2}
$$
Indeed $RJ=1$, $JR\Pi=\Pi$, $\Pi J=J$. Conversely a vector in
the kernel of the restriction or a missing target contradicts
invertibility by the first column or last row of (1). On a
complex disk with invertible $W$ the same argument gives the
inverse of the restriction and (2) by continuation. The
angle argument in N Lemma 119.2, printed pp. 968–969, uses an
invertible square cell stencil. Formula (1) implements its
two tests directly for the retained columns of the adjoint rule.

At real arguments the creation and removal outputs on **arbitrary**
fine vectors have matrices
$$
   E_p^\dagger=T A_F,\qquad E_h^\dagger=(B K A_G H)^\dagger,
   \qquad \mathcal M=B K A_F .                                      \tag{3}
$$
Continue the removal operator as a row with $E_h=B K A_G H$
as in A/integrand 83–95. For norm estimates either reflected
kernel may be used on a centered disk. The ordered contractions
are $\mathcal M$ and $1-\mathcal M$, with the signs and order of
A/determinant (6)–(7). These formulas arise before multiplying a
projected **input argument**. The raw list in A/division_sites
122–159 and the reduced comparison list use (3) directly.
For an incoming excitation use also the independently repaired
$1-P_1$ or $P_1$ at its fine argument, where $P_1$ is the
incoming projection in A/regions §1 and need not equal $P$.

For example $T A_F B P=0$ implies $E_p^\dagger P=-E_p^\dagger C$,
and $(1-P)E_h=C P E_h$. At $C=0$ both extra components vanish.
Also $K A_G(1-H)=0$ in the exact inverse. These are identities
of the assembled kernels on intact data. They are unnecessary
for estimating individual terms below. In particular a coarse
output projection in a graph formula cannot simply be removed.

## 2. Uniform free gap, including zero

Use subscript $0$ for the translation-invariant symbols with
$C=0$ and zero wave. This is a calculation on the **cover**.
There is no flat odd connection on the physical torus.
In orthonormal cell Fourier coordinates let
$$
 q_l=(p+2\pi l)/L,\qquad t_l=L^{-1/2}h_L(q_l)^4,\qquad
 h_L(q)=\prod_{\mu=1}^4\frac{\sin(Lq_\mu/2)}{L\sin(q_\mu/2)}.
$$
The centered offsets and aliases have $|l_\mu|\le(L-1)/2$.
$t_l$ is the column of $S^\dagger$ since four independent
centered boxes each give the displayed average and the cell
transform contributes $L^{-2}$ to the position prefactor
$L^{3/2}$. In free space the path order has no effect.

Use the uniform strip of A/bands (1)–(5) for the two projections,
with $j=4$, $\theta_M=1/M$. For $p\ne0$ write $X_l$ and $X'$
for the fine and coarse graphs over plus. The actual sign branch
is the positive Wilson root
$\omega^2=(-1+\sum(1-\cos q_\mu))^2+\sum\sin^2q_\mu$.
Then $X_l=-i(\gamma\cdot v_M(q_l))_{-+}$ where the smooth
blocked vector is the sum of the Wilson
$\sin q/(\omega-1+\sum(1-\cos q_\mu))$ over width-$M$
aliases with weights $h_M(q)^8/M$. Group by $l$ using
$h_{LM}(q)=h_L(Mq)h_M(q)$ to get
$$
                 X'=\sum_l |t_l|^2 X_l=S X S^\dagger .              \tag{4}
$$
This uses every alias at accumulated width. In particular there
is no residual wave hidden in the band.

To solve $A_F u+A_G w=(f,g)$ on $\operatorname{ran}\Pi$ for
real $p\ne0$, take
$$
 w_-=(1+X'X'^\dagger)^{-1}(g-SXf),\quad
 w_+=-X'^\dagger w_-,\quad u_+=f-S^\dagger w_+,\quad u_-=X u_+.
$$
The stack sending $g-SXf$ to $w$ has norm
$(1+|v_{LM}(p)|^2)^{-1/2}\le C|p|$ by the common pole estimate
$v_{LM}(p)=2p/|p|^2+O(1)$ near zero. The geometric sum bounds give
$\|S\|\le C/\sqrt L$, $t_0\ge c/\sqrt L$ on the real cube,
$\|X_0\|\le CL/|p|$ and $\|X_l\|\le CL/|l|$ for $l\ne0$.
Thus $w$ costs at most $C\sqrt L$, $u_+$ at most $C$ and the
nonprincipal $u_-$ at most $CL$ on unit input. Recover the
remaining $u_{-,0}$ from
$\bar t_0 u_{-,0}=g-w_- -\sum_{l\ne0}\bar t_l u_{-,l}$.
This costs at most $CL$ too.

At $p=0$ one has $H=P_-$ and the principal fine occupied
space is minus. All other $t_l$ vanish, so the unique solution is
$$
 w_+=\sqrt L f_0,\quad w_-=0,\quad
 u_{+,0}=0,\quad u_{-,0}=\sqrt L g,\qquad
 u_l=(f_l,X_l f_l)\quad(l\ne0).                                     \tag{5}
$$
The lower bounds in the two real Gram tests are consequently
$cL^{-2}$, and $\|W_0^{-1}\|\le CL$ everywhere by (2).

## 3. The pole cancels in each actual end

For $p\ne0$, with $z$ an arbitrary **coarse** spinor, the
adjoints of the open maps at real free data are
$$
 E_{h,l} z=t_l\binom{1}{X_l}P_+H z,\qquad
 E_{p,l} z=t_l\binom{-X_l^\dagger}{1}P_-(1-H)z .                      \tag{6}
$$
Indeed the first solves the retained solve with target $A_GHz$
and $w=0$ by (4). For the second take $v=(1-H)z$ and solve the
adjoint with data $(0,v)$ by setting $g=v_-$ and
$f_l=-t_l X_l^\dagger v_-$. Then $(f,S^\dagger g)\in\ker P$
and $(S f,g)=v$ by (4). At zero use (5). Only alias zero
survives, mapping minus to minus for the hole and plus to plus
for the particle, both with multiplier $\sqrt L$.

On a fixed sufficiently small complex strip, use the reflected
continuations of real adjoints. The geometric-sum denominator
gives $|t_l|\le CL^{-1/2}\prod(1+|l_\mu|)^{-4}$, $|t_0|\ge
cL^{-1/2}$ there. For nonprincipal aliases the strip fits the
cone of A/bands §2, so $\|X_l\|\le CL/|l|$ there, also for the
reflected adjoint. At the principal alias take the analytic
identity
$$
 t_0^2 X_0 P_+H=P_-H-\sum_{l\ne0}t_l^2 X_l P_+H
$$
and its complement with $-X_l^\dagger,P_-(1-H)$ and $P_+(1-H)$.
The right sides are bounded on that strip, giving a continuation
even where the bare graph is singular. After applying the inverse
cell transform $L^{-2}\sum_l e^{iq_l\cdot r}$ at a fixed fine
offset $r$, the norm of either column is at most $CL^{-3/2}$.
The phases are bounded and the fourth powers are summable.
Reindexing aliases identifies the cube boundaries, so the
position columns are periodic analytic functions of $p$.
Contour displacement therefore gives for the direct free
coefficients at every offset
$$
    \sum_{z\in\mathbb Z^4}e^{c|z|_1}\|E_{*,0}(r,z)\|
                             \le CL^{-3/2},\qquad *=h,p .             \tag{7}
$$
The identity at zero is also the sum of these position
coefficients, namely $L^{-3/2}P_-$ or $L^{-3/2}P_+$ with
spin and real color. This fixes both the power and its raw
chirality. The individual terms of an inverse expansion must
still be controlled before summing the incoming word coefficients.
[Transport](transport.md) does this on actual odd charts.
