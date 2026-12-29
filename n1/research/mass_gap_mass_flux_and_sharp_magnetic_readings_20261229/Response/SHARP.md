# Finite displacement and the measured two-column gap

This supplement gives two refinements. Section 1 is sharp for the
specified **abstract scalar data**. Sections 2–4 use additional information
in the original magnetic word and its sampled columns. They provide
uniform inequalities for any supplied Band. They make no assertion
that the abstract extremizers are magnetic configurations.

All projectors act on the finite counting Hilbert space. A projector
also denotes its range. Use $P,Q,F,A,W,Z,J$ as in the [comparison](README.md).
In particular $Q=I-P$, $A\subset P$ and $W\subset Q$ have dimensions
six and two, $\dim P-\dim F=4$ and $W$ is one antiunitary pair.
Write $\gamma$ for the common minimum on $Q$ and $Z^\perp$ in
half-overlap units. Set $L=P\ominus P(F\cap W^\perp)$.
In the source application take $w=w_1$, the second neutral column.

## 1. An exact scalar equation and optimal bounds for a measured response

For a unit $w\in W$ put
$$
 x=\|(I-F)w\|^2,\quad a=1-x,\quad q=\|LFw\|=m/n,\quad
 h=\frac{q^2}{a^2+q^2},\quad k=(6n)^{-2}.
$$
Here $n\ge 1$, $0\le t\le 1/1024$ and $x\le\tau=(t/n)^2<k$. On $R=Q\ominus W$ the squared opposite
test is at least $k$. Both $x$ and $q$ are independent of the choice
of $w$ by pairing. The following bounds use **unscaled squared** gaps.
$$
 \boxed{\quad
 \frac{2kh}{k+x+\sqrt{(k+x)^2-4kh}}
 \ \le\ \gamma^2\ \le\ \frac{q^2}{a}.
 \quad}                                                     \tag{1}
$$
Both endpoints can be attained at the same values of $x,q,k$ by
possibly different projections. If only $q$ and the ceiling $\tau$
are available, use $x=\tau$ throughout (1), including in $a,h$.
This too gives optimal endpoints for those scalar data.

**Proof.** On $W\oplus R$ write
$$
 T=Q(I-F)Q|_Q=\begin{pmatrix}xI&B^*\\ B&C_R\end{pmatrix},
 \qquad kI\le C_R\le I .
$$
The symbol $B$ in this section denotes just this block.
A Hermitian endomorphism commuting with $J$ on $W$ is scalar, since
an eigenvector and its orthogonal partner span $W$. In particular
$WF|_W=aI$. For $0\le z<k$ the Schur complement of $C_R-zI$ is
a scalar multiple of the identity. The scalar is
$$
 f(z)=x-z-\langle Bw,(C_R-zI)^{-1}Bw\rangle .
$$
It decreases strictly, with $f(0)\ge0$ and $f(x)\le0$.
Its unique root in $[0,x]$ is exactly $\gamma^2$ by block elimination.
At this root $w-(C_R-zI)^{-1}Bw$ is a nonzero minimizing vector
in $Q\subset Z^\perp$. The kernel of $T-zI$ has dimension two.

The zero-parameter Schur value has a useful exact expression. Minimize
$\|w+r-y\|^2$ over $r\in R,y\in F$. Eliminating $y$ first gives
$f(0)$. Eliminating $r$ first gives
$\min_{y\in F}(\|Py\|^2+\|w-Wy\|^2)$.
Write $y=Fb+u$ with $b\in W$, $u\in F\cap W^\perp$.
The two terms are orthogonal in this decomposition of $y$, and
$Wy=ab$. At fixed $b$ the minimum of $\|Py\|$ is $q\|b\|$
by cancellation of the regular plus component. Hence
$$
 f(0)=\min_{b\in W}\big(q^2\|b\|^2+\|w-ab\|^2\big)=h.
$$
In particular $h\le x$, equivalently $q^2\le ax$.
At the root $z$ the resolvent identity gives
$$
 h=z\left(1+\langle Bw,C_R^{-1}(C_R-zI)^{-1}Bw\rangle\right)
 \le z\left(1+\frac{x-h}{k-z}\right).
$$
Therefore $z(k+x-z)\ge kh$. This proves the lower endpoint
since the polynomial on the left increases on $[0,x]$.
For the upper endpoint cancel the regular plus component of $Fw$
as above. The resulting $y$ has $\|Py\|=q$ and $\|y\|^2\ge a$.
The minimum ratio for $P|_F$ equals $\gamma$ by
$\|Q|_F\|=\|F|_Q\|$. This proves (1).

**Attainment.** For any $0\le x\le\tau$, $0\le q^2\le ax$, tensor
the real symmetric matrix
$$
 T_y=\begin{pmatrix} x & \sqrt{y(x-h)}\\
                     \sqrt{y(x-h)} & y\end{pmatrix}
$$
with the identity on one complex partner pair. Take $W$ as the first
pair, with the usual $J(z_1,z_2)=(-\bar z_2,\bar z_1)$ on each pair.
Use $y=k$ for the lower endpoint and $y=a/(1-h)$ for the upper.
Both choices lie in $[k,1]$ since $k<a$ and $h\le x$. The determinants of the scalar blocks
of $T_y$ and $I-T_y$ are $yh$ and $a-y(1-h)$, so $0\le T_y\le I$.
Realize this compression using the range projector $F$ of the isometry
$$
 z\longmapsto (\sqrt{T_y}\,z,\sqrt{I-T_y}\,z)
$$
into a plus copy and a minus copy. Add four unoccupied plus directions.
If equal chiral dimensions are desired, add four unoccupied minus
directions, where $T$ acts as identity. The low plus trial space can
be the four added directions and the lower eigenpair in the plus
copy. The larger eigenvalue is at least $y\ge k$ and the smaller at
most $x$, so both original complementary and low inequalities hold.
The isometry intertwines the partners. The zero Schur value is $h$,
hence the measured $q$ agrees by the identity just proved.
For $y=k$ the characteristic equation gives the lower endpoint,
and for $y=a/(1-h)$ the other eigenvalue is one, leaving
$yh=q^2/a$. For $0<q^2<ax$ the upper endpoint
$z=q^2/a$ is strictly smaller than $h$ since $a^2+q^2<a$. Substitution
in the characteristic polynomial $z^2-(x+y)z+yh$ at $y=k$ gives a strictly negative value,
since it vanishes at $y=a/(1-h)>k$ and has slope $h-z>0$ in $y$.
Thus $m$ and even $(m,x)$ generally do not determine the exact gap.

For fixed $q>0$ the feasible interval extends upwards to $\tau$ since
$x(1-x)$ increases there. The upper endpoint increases with $x$.
For the lower root $z$ implicit differentiation gives
$$
 (k+x-2z)z'=kh'-z,\qquad
 \frac{h'}h\le\frac2{1-x}\le\frac1{k+x},\qquad z\ge\frac{kh}{k+x}.
$$
Here $k\le1/36$ and $x\le 1/1024^2$. Thus $z'\le0$.
For $q=0$ both endpoints are zero. This proves the ceiling-only claim.

## 2. Use the original eight-direction estimate before rounding

Return to the magnetic comparison constant $B$, path constant $D$,
link constant $C$ and $t=(1+DC)\epsilon$. Define
$$
 \alpha=DC\epsilon+|2B+D|/n,\qquad
 u=\alpha+\mathrm{trialCost}(0)/n,\qquad
 b=1/2-\alpha,\quad d=u/b,\quad s=\sqrt{1-d^2}.
$$
Write $W_0,W_\epsilon$ for the unshifted and shifted reference words
at the actual width, $\Gamma=2P-I$ and $G=n\Gamma D_F=n(F-Q)$.
This $G$ is self-adjoint. Use $T_0=A\oplus W$ for the trial projector.
By `occupied_difference`, $\|G-n\Gamma W_0\|\le\alpha$.
The actual witness used in `settled_trials` at zero comparison cost is
$\eta=\mathrm{trialCost}(0)/n^2$. It applies to the word itself via
`word_linear` and `matrix_realization` as in `word_trials`.
Thus $n\eta<\epsilon/12$ and $\|GT_0\|\le u$. The last step uses
orthogonality of $G A\subset F$ and $G W\subset F^\perp$.
Readiness gives $\alpha\le t-\epsilon/2$, so $u<t-5\epsilon/12<b$.

By `full_kernel` in `EightRead.lean`, $W_0$ has floor $1/(2n)$ on a subspace
of codimension at most eight. Hence $G$ has floor $b$ there.
Let $E$ be the spectral projection of $|G|$ on $[0,b)$.
Its rank is at most eight by intersection with that subspace.
The spectral floor $b$ on $I-E$ gives
$b\|(I-E)T_0 y\|\le\|G T_0 y\|\le u\|y\|$ for every $y$.
Thus $\|(I-E)T_0\|\le d<1$ and the rank is exactly eight.
Reversing this projection at equal rank gives $\|E-T_0\|\le d$.
Since $G^2=n^2 D_F^*D_F$ commutes with $P$ and $J$, the plus and
minus ranks of $E$ are six and two by injection of $A,W$.
On the minus pair $G^2$ is scalar with value $(n\gamma)^2$.
In particular, for the unit neutral $w=w_1$,
$$
 \|EGw\|=n\gamma\|Ew\|,\qquad s\le\|Ew\|\le1 .                \tag{2}
$$

Let $v=\|R_1\|$ and $X=(i\epsilon/\sqrt2)V_1$. Here $X$ is the
signal of 78 multiplied by $n$. Both colour terms of $V_1$ are plus. Consequently
$\|Gw-X\|\le\delta$ for the same scaled Taylor error.
Write $X=\epsilon v(r+z)/\sqrt2$ with unit $r\in A$,
$z\in P\ominus A$ incorporating the phases and minus sign.
Both are charged. Section 3 shows $v>0$ on every ready grid. Then
$$
 \boxed{\quad
 \frac{v(s-d)}{\sqrt2}-\frac{\delta}{\epsilon}
 \le \frac{n\gamma}{\epsilon}\le
 \frac{v(s+d)/\sqrt2+\delta/\epsilon}{s}.
 \quad}                                                        \tag{3}
$$
Indeed $\|Er\|\ge s$ and $\|Ez\|\le d$ give the lower bound by (2).
For any unit $e\in E$, put $j=\|(I-T_0)e\|\le d$. Then
$|\langle e,r+z\rangle|\le\sqrt{1-j^2}+j\le s+d$ since
$d<1/\sqrt2$. Take the supremum and use (2).

For a uniform numerical bound put $f(t)=384t^2/(1-12t)$.
The shift inequality gives $\epsilon\ge f(t)$.
On $[0,1/1024]$, $0\le f'(t)\le768t/(1-12t)^2<1$.
Thus both $t-f(t)/2$ and $t-5f(t)/12$ increase.
At $t=1/1024$, $f(t)=96t/253$. It follows that
$$
 d\le \frac{213}{129331}.
                                                               \tag{4}
$$
The derivation uses a ready grid, a supplied Band in the patch and the
indicated error in (3). No extra Gram hypothesis enters (4).

**Measured response at finite displacement.** A ready grid has a
stronger complementary floor than the one used in Section 1. If
$y\in Q\ominus W$ then $T_0 y=0$ and $\|Ey\|\le d\|y\|$. Hence
$$
 n^2\|(I-F)y\|^2=\|Gy\|^2\ge b^2(1-d^2)\|y\|^2 .
$$
Use (1) with $k_*=(b^2-u^2)/n^2$ and $\tau_*=u^2/n^2$ in place of
$k,\tau$. Indeed $x\le\tau_*<k_*$ and $k_*\le1/36$ since $n\ge32$.
The ceiling-only endpoint argument also applies. For either input
choice ($x$ measured or replaced by $\tau_*$), $q^2\le ax$ yields
$h\ge q^2/a$. The lower squared endpoint is at least
$k_* h/(k_*+x)$ and the upper is $q^2/a$. For $m>0$ the ratio of the
upper **gap** endpoint to the lower is therefore at most
$$
 \sqrt{1+x/k_*}\le (1-d^2)^{-1/2}<1.00000136 .
$$
This comparison uses only readiness and the measured $m$ at the same
Band. It does not estimate the size of $m/\epsilon$. The extremizers of
Section 1 establish sharpness for the scalar tests, without imposing
the additional magnetic word identities.

## 3. Exact sampled reader weight

The actual positive reader uses residue zero in each plane. For
$m=1,2$ write
$$
 \theta_m(x,y)=(2m)^{1/4}\sum_{j\in\mathbb Z}
   e^{-\pi m(x-j)^2} e^{2\pi i m j y},
 \qquad
 H_m(n)=\sum_{p\in\mathbb Z}e^{-\pi n^2p^2/(2m)} .
$$
These are the literal amplitudes and normalization in
`MagneticGroundCover947`. The sample weight is $n^{-2}$ in four
dimensions. Reflection of the third coordinate leaves the mean square
unchanged by the unit phase under an integer translation and a grid
permutation. The spin and colour embeddings are isometries for this
column. On every ready grid,
$$
                         v=H_1(n)H_2(n).                           \tag{5}
$$

To see this, average $|\theta_m|^2$ over $y=l/n$. Only differences
$j-j'=(n/m)p$ survive. These differences are even since $4\mid n$.
Completing the square in the two Gaussians and absorbing the integral
half-difference by reindexing gives
$H_m(n)\sqrt{2m}\sum_j e^{-2\pi m(x-j)^2}$.
The periodized Gaussian in this expression, including $\sqrt{2m}$,
has Fourier coefficients $e^{-\pi k^2/(2m)}$. Indeed unfolding gives
the real Gaussian transform. Its value at zero is one, and integrating
by parts in the transform at real frequency $\xi$ gives the differential
equation $g'(\xi)=-(\pi\xi/m)g(\xi)$. All series are absolutely
convergent. Averaging over $x=l/n$ retains $k\in n\mathbb Z$, giving
another $H_m(n)$. Multiplying the two plane means and taking the
positive square root proves (5).

Since $n\ge32$, each factor is at most $1+2p/(1-p)$ with
$p=16^{-256}$, using $e^\pi>16$ and $j^2\ge |j|$ on integers.
Thus $1\le v<1+10^{-300}$. With (4), inequality (3) gives
$$
 \begin{array}{c|c}
 \delta/\epsilon\text{ at most} & n\gamma/\epsilon\\ \hline
 1/32 & [0.67469,0.73953]\\
 1/20000 & [0.70589,0.70833]
 \end{array}
$$
In particular the common Gram delay can be omitted from the first
line if one keeps readiness and the actual per-column response bound.
This does not recover that bound from the compressed implication.

## 4. A quadratic error at fixed shift on sufficiently late grids

Let $S$ project onto both charged colours and $N=I-S$ onto the neutral
colour. In particular $Sr=r$, $Sz=z$ and $[S,T_0]=0$. We will use
$$
 \|[G,N]\|\le\alpha,\qquad p_n:=\|SGr\|\le
 \frac{|2B+D|+M\epsilon^2+\mathrm{trialCost}(0)}{n} .               \tag{6}
$$
Here $M$ is a finite constant independent of width and grid.
The first bound follows because the unshifted word preserves colour
sectors and $\Gamma$ acts on spin. For a self-adjoint $G$ the norm of
$[G,N]$ equals $\|NGS\|$ by the off-diagonal block form.

For the second bound we give the source argument to ensure that it
introduces no extra locality or comparison assumption. In the actual
seamed reference links the winding rotation is diagonal. The only
shifted factor is the Cayley matrix with off-diagonal parameter
$-i(\epsilon/n)\phi/2$ along the first axis. At zero shift the link
is diagonal, and its derivative in the variable $\epsilon/n$ is
off-diagonal. This holds for the inverse step at the previous row too.
In the adjoint action the derivative is therefore a commutator with
an off-diagonal matrix composed with a diagonal conjugation. It maps
charged matrices into neutral ones and neutral matrices into charged
ones. This uses `color_basis` in `ColorRead.lean`.
The first two derivatives of every step
operator are bounded by constants $M_1,M_2$ on the entire parameter
segment. Indeed the profile is bounded on the compact reflected box,
the Cayley denominator is at least one, diagonal factors are unitary
and the site permutation is independent of the parameter.

For a path of length $l$, the first derivative at zero still changes
colour sector. The second derivative has norm at most
$l M_2+l(l-1)M_1^2$ by the product rule and unitarity. The spin
multiplier preserves colour and costs at most $\|KOp(k,z')\|$ for
offset $z'$ with path length $l=\mathrm{indexLength}(z')$.
The uniform second absolute moment in `KOp_weighted_uniform`
bounds the sum of these costs weighted by $(1+l)^2$.
Termwise Taylor remainders in `word_sum` thus give
$$
 \|S(W_\epsilon-W_0)S\|\le M(\epsilon/n)^2
$$
with $M$ equal, for example, to half that moment bound times
$M_2+M_1^2$. The expansion is only for the reference word.
Apply `band_moved` to compare the actual graph to this word and use
$\|W_0 r\|\le\mathrm{trialCost}(0)/n^2$. This proves (6) without
differentiating the graph, the patch or any interacting source.

**Cancellation of the linear angular loss.** Let $R_h$ be the inverse
of $G$ on $I-E$, extended by zero on $E$. It is self-adjoint, has
norm at most $1/b$, and $R_hG=GR_h=I-E$. Set $y=R_h z$.
Because $[N,T_0]=0$ and $\|E-T_0\|\le d$, we have
$\|[N,E]\|\le d$. Here the commutator with the projector $N$ just
retains the two off-diagonal blocks of the self-adjoint difference,
up to sign. In particular $\|ENy\|\le d/b$ and $\|R_h N E\|\le d/b$.
Now $Nz=0$ gives
$$
 (I-E)Ny=R_h GNy=-R_h NEz+R_h[G,N]y .
$$
Since $\|Ez\|\le d$, the right side has norm at most
$(d^2+\alpha/b)/b$. Adding the two squared norms and using
$\alpha/b\le d$ and (4) gives $\|Ny\|\le 3d/(2b)$.
The cross term in the projected leading response consequently satisfies
$$
 |\langle z,Er\rangle|
 =|\langle y,Gr\rangle|
 \le p_n/b+3d^2/2 .
$$
Here $\|NGr\|\le\alpha$ by (6). The diagonal terms obey
$1-d^2\le\|Er\|^2\le1$ and $0\le\|Ez\|^2\le d^2$.
Thus for $H_n=2d^2+p_n/b$ we obtain
$$
 \left|\frac{\|EX\|^2}{\epsilon^2v^2}-\frac12\right|\le H_n .
$$
Whenever $H_n\le1/2$, equation (2) yields the finite estimate
$$
 v\sqrt{1/2-H_n}-\delta/\epsilon
 \quad\le\quad \frac{n\gamma}{\epsilon}\quad\le\quad
 \frac{v\sqrt{1/2+H_n}+\delta/\epsilon}{\sqrt{1-d^2}} .             \tag{7}
$$
One can combine (7) with (1) or (3) by intersecting the intervals.

For fixed selection and $B$, $d$ tends to
$(t-\epsilon)/(1/2-t+\epsilon)\le157/129379<0.001214$ by the
monotonicity used for (4). Also $p_n/b\to0$ by (6), and the scaled
Taylor error divided by $\epsilon$ is bounded by
$(|2B+D|+C_\epsilon)/(n\epsilon)$.
Choose a common threshold giving $d\le0.001214$,
$p_n/b\le10^{-8}$ and $\delta/\epsilon\le10^{-8}$.
These conditions are uniform over all supplied widths and Bands
in the prescribed patches. For fixed admissible $j$ the maximum with
the `original_sizes` threshold, after requiring $3^l$ above this new
cutoff, works for every $i$. Equations (5) and (7) give
$$
                  0.7071046\le n\gamma/\epsilon\le0.7071095 .
$$
The fixed-shift residual in (7) is quadratic in $DC\epsilon$ after
the grid errors vanish. The interval does not assert convergence at
fixed shift. The numerical cutoffs here are bounds on errors. The
underlying integer delay still depends on the source constants.
See [the exact rational checks](endpoint_check.py) for every rounding.
