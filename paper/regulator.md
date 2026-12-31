# From a fine plaquette to a local gluino

[The argument](main.tex) · [Finite sources](sources.md) · [Bounds for link derivatives](locality.md) · [Lean statement](../formal/overlay/Paper/Target.lean)

Why can a massless gluino have a local lattice operator? The spectral gap needed
to define its sign function belongs to the **Wilson kernel**. The resulting
massless **overlap operator** may have [exact zero modes](flat-modes.md).
[Counting small modes](low-modes.md) uses the same Wilson square,
keeping the error at the site where it occurs.

This is the two-spacing regulator of [Steps 1–4](claims.json). The gauge field
has $2N$ sites per axis and spacing $a/2$. The gluino has $N$ sites per axis
and spacing $a$. Its boundary condition is antiperiodic on every axis. All
bounds below hold for every positive integer $N$.

## 1. Color factors

In [Step 1](../formal/overlay/Paper/Step01.lean), $g\in SU(2)$ acts by
$X\mapsto gXg^\dagger$ on traceless matrices. This action preserves the
Hermitian traceless subspace and its inner product
$\operatorname{tr}(XY)/2$. In the three Pauli matrices it is real orthogonal.
It has determinant one by connectedness. Conjugation composes, so the action
is a representation. Its derivative is $\operatorname{ad}(X)Y=XY-YX$.

A traceless anti-Hermitian $X$ has eigenvalues $x,-x$ in the doublet. On
the diagonal traceless line and the two off-diagonal matrix units the
eigenvalues of $\operatorname{ad}(X)$ are $0,2x,-2x$. Thus

$$
\operatorname{tr}_{\rm ad}\operatorname{ad}(X)^2=8x^2=4\operatorname{tr}_{\bf 2}X^2,
\qquad
\operatorname{tr}_{\rm ad}\operatorname{ad}(X)^3=0 .
$$

Polarizing the square and cube gives the bilinear trace and the vanishing
symmetrized cubic trace in `Paper.step01`. Complex linearity extends the identities
to traceless complex matrices. The scalar parts of the arguments in the cubic
identity drop out of commutators. The center acts trivially. In particular the
invariant color pairing **allows** a mass term. The
[November argument excluding it for chiral matter](november.md#color-and-masses)
cannot establish Step 11 here.

## 2. Which plaquettes enter the sign function?

At matter site $x$ the fine site is $2x+\mathbf 1$, with one added to all
four coordinates. The shift $T_\mu$ uses the adjoint of the product of the two
consecutive links in direction $\mu$. It includes a minus sign on crossing
the chosen seam. Moving a seam amounts to conjugating by the sign on the slab
between its old and new positions. Shifts in distinct directions see the same
product of signs in either order, including on a torus of side one.

[The target](../formal/overlay/Paper/Target.lean) has a product of Wilson
weights and cutoff factors $c(U_p)$ over fine plaquettes $p$. Where the
product is nonzero, `IsCutoff.small` gives $\|U_p-1\|\le 1/1000$ in the
doublet operator norm. Reversing a plaquette preserves this norm.

Compare the two paths along the boundary of a $2\times2$ square. Their
words in the two distinct directions $i,j$ are related by

$$
iijj\longrightarrow ijij\longrightarrow jiij
\longrightarrow jiji\longrightarrow jjii .
$$

Each swap replaces two consecutive links. Multiplying their difference by
the inverse of the second path gives $U_p-1$. All other factors are unitary.
The difference of the two boundary transports therefore has norm at most
$4/1000$, also when sites coincide after periodic identification.

For a unitary $g$, in the Hilbert–Schmidt norm on traceless matrices,

$$
gXg^\dagger-X=(g-1)Xg^\dagger+X(g^\dagger-1),
\qquad
\|\operatorname{Ad}(g)-1\|\le 2\|g-1\| .
$$

Consequently, for the two-link gluino transport,

$$
\|[T_i,T_j]\|\le \frac{8}{1000}=\frac1{125}<\frac1{60}.
$$

This is exactly the comparison needed for
[`Regular (fermionLinks U)`](../formal/overlay/Paper/Step02.lean).
It extends to the closed support by continuity. It also holds with either
or both shifts inverted since $[T_i^{-1},T_j]=-T_i^{-1}[T_i,T_j]T_i^{-1}$.
[`wilsonFamily`](../formal/overlay/Paper/Wilson.lean) uses this argument
to pass the actual fine weight to [Step 3](../formal/overlay/Paper/Step03.lean).

## 3. The lower bound without a square-root loss

Use the four Euclidean gamma matrices of
[Step 2](../formal/overlay/Paper/Step02.lean), Hermitian with
$\gamma_i^2=1$ and $\gamma_i\gamma_j=-\gamma_j\gamma_i$ for distinct axes.
They commute with the shifts. The chirality matrix $\gamma_5$ is their
ordered product. Use the operators of November Lemma 116.3,

$$
l_i=1-\tfrac12(T_i+T_i^\dagger),\qquad
s_i=\frac{T_i-T_i^\dagger}{2\mathrm i},\qquad
2l_i=(1-T_i)^\dagger(1-T_i),\quad s_i^2=2l_i-l_i^2 .
$$

Here $0\le l_i\le2$, $\|s_i\|\le1$. Write $\epsilon$ for a common bound on
the commutators of distinct signed shifts. By the triangle inequality it
also bounds $[l_i,s_j]$, $[s_i,s_j]$ and $[T_i,l_j]$ in norm for $i\ne j$.

With spatial directions $0,1,2$ and time $3$, the Hermitian Wilson kernel is

$$
H_W=\gamma_5\left[-1+
\sum_{\substack{i=0,\ldots,3\\\text{axes}}}(l_i+\mathrm i\gamma_i s_i)\right],
\qquad \|H_W\|\le 1+4(2+1)=13 .
$$

Anticommuting $\gamma_5$ through the gamma matrices and canceling
$l_i^2-2l_i+s_i^2$ yields the exact expansion

$$
\begin{aligned}
H_W^2={}&1+
\sum_{\substack{i<j\\\text{axis pairs}}}(l_il_j+l_jl_i)
+\mathrm i\sum_{\substack{i\ne j\\\text{ordered axes}}}\gamma_j[l_i,s_j]\\
&+\sum_{\substack{i<j\\\text{axis pairs}}}\gamma_i\gamma_j[s_i,s_j].
\end{aligned}
$$

The first sum needs a lower bound. Move **one** factor of $1-T_i$ past $l_j$.

$$
\begin{aligned}
l_i l_j+l_j l_i
={}&(1-T_i)^\dagger l_j(1-T_i)\\
&+\tfrac12(1-T_i)^\dagger[1-T_i,l_j]
+\tfrac12[l_j,(1-T_i)^\dagger]\,(1-T_i).
\end{aligned}
$$

The first term is positive. Each of the last two has norm at most
$\epsilon$. The other two sums in $H_W^2$ have twelve and six terms.

$$
H_W^2\ge (1-6\cdot2\epsilon-12\epsilon-6\epsilon)1
=(1-30\epsilon)1 .
$$

| Hypothesis | Bound on $H_W^2$ |
|---|---|
| `Regular` on the gluino lattice | $1-30/60=1/2$ |
| `IsCutoff` on the fine lattice | $1-30/125=19/25$ |

## 4. Chirality and decay

For the massless operator $D=(1+\gamma_5\operatorname{sign}H_W)/2$ the
spectral gap gives $(\operatorname{sign}H_W)^2=1$. Thus

$$
(2D-1)\gamma_5(2D-1)=\gamma_5,
\qquad \gamma_5D+D\gamma_5=2D\gamma_5D.
$$

The spectrum of $1-H_W^2/256$ lies in $[0,511/512]$. The binomial series gives

$$
\operatorname{sign}H_W=
\frac{H_W}{16}
\sum_{\substack{k\ge0\\\text{binomial series}}}
\frac{\binom{2k}{k}}{4^k}(1-H_W^2/256)^k .
$$

For two sites at largest periodic coordinate distance $d$, the $k$-th
term vanishes between them if $2k+1<d$. At $d\ge1$, bounding the binomial
coefficient divided by $4^k$ by one gives the following bound on the spin
and color block between $x$ and $y$.

$$
\|D(x,y)\|
\le\frac{13}{32}
\sum_{\substack{k\ge\lfloor d/2\rfloor\\\text{geometric tail}}}
(511/512)^k
=208(511/512)^{\lfloor d/2\rfloor}.
$$

At $d=0$ use $\|D\|\le1$. Both estimates imply the entry bound with
constant $300$ in `Paper.step02`. Taking a separate absolute value for every
expanded path would lose the spectral cancellation. The
[local expansion proof](locality.md) retains it while counting the sites
on which each term depends.

The [finite source calculation](sources.md) starts here. It never uses
$D^{-1}$ at a gauge field with a zero mode.

## 5. A change outside a ball

The fine cutoff gives the stronger lower bound $19/25$. Keep that
number in the series. Since $13^2<256$,

$$
0\le 1-H_W^2/256\le (1-19/6400)1=\frac{6381}{6400}1.
$$

Truncate just before term $k$. At $k\ge1$ the polynomial has degree
$1+2(k-1)=2k-1$ in the one-hop kernel. At $k=0$ the truncated overlap
is the constant matrix $1/2$. The operator norm of the discarded tail
is at most

$$
\frac{13}{32}\,
\frac{(6381/6400)^k}{1-6381/6400}
=\frac{2600}{19}(6381/6400)^k .
$$

At distinct sites $x,y$ take $k=\lfloor d(x,y)/2\rfloor$, where
$d$ is the largest periodic coordinate distance in gluino units.
The polynomial has zero block between them. At coincident sites use
$\|D\|\le1$. This gives

$$
\|D(x,y)\|\le\frac{2600}{19}
(6381/6400)^{\lfloor d(x,y)/2\rfloor}.
$$

For two gauge fields $U,V$ on the closed support of the Wilson weight,
keep the same seam. For every gluino edge with both endpoints within
$2k-1$ of $x$, require equality of both fine links on that edge. Then
the truncated polynomials agree in row $x$. Each path starts there,
takes at most $2k-1$ hops and uses only those links. Subtracting the
two tails gives, for every $y$,

$$
\|D(U)(x,y)-D(V)(x,y)\|\le
\frac{5200}{19}(6381/6400)^k .
$$

For $k=0$ no agreement is needed. The comparison uses only the two
endpoints in configuration space. No path of admissible fields is
required between them.

[Lean proves the gap and both estimates on entries](../formal/overlay/Paper/OverlapBound.lean).
The operator-norm tail above bounds the whole spin and color block as
well, by composing with the isometric site inclusion and its adjoint.
[Passage to the closed support](../formal/overlay/Paper/Support.lean)
uses continuity of each plaquette, so the argument includes boundary
fields at which the weight itself may vanish.
