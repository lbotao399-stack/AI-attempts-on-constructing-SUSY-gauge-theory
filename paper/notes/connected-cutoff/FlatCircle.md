# Negative physical vacuum directions for every positive even side

For each even $N\ge2$, every real $\beta$ and every `IsCutoff`, there exists a continuous gauge-invariant scalar coefficient of the empty even `wordPair` on the closed positive half such that the real part of its reflected `Paper.expectation` is strictly negative. The coefficient can depend on $N$ and uses the shared links. This is a finite-volume obstruction along arbitrary growing even sizes. For the normalized flat phase matrix we also prove a uniform lower bound approaching zero faster than every inverse power. The construction gives no negative limit for fixed continuum fields away from the planes.

## Splices and the scalar kernel

Keep the fine and coarse reflection, antiperiodic cut and Pfaffian conventions of [FlatGram.md](FlatGram.md). Use
$$
h(\alpha)=\mathrm{diag}(e^{i\alpha/2},e^{-i\alpha/2}).
$$
The positive half $X_\alpha$ has all links equal to $1$ except the time links starting at fine time $0$, which equal $h(\alpha)$. On `splice` of $X_\alpha,X_\eta$ at identity shared links, the only other nontrivial time links start at $2N-1$ and equal $h(\eta)^{-1}$. The fine plaquettes are all $1$. The coarse `fermionLinks` have only one possible twist, at the temporal start $N-1$, with value $h(\eta)^{-1}h(\alpha)$. Set $z=e^{i(\alpha-\eta)}$. The adjoint eigenvalues there are $1,z,z^{-1}$.

Write $T_j$ for the signed coarse hops. They commute. Their spatial eigenvalues are $e^{ip_j}$ with $p_j=(2l_j+1)\pi/N$, $0\le l_j<N$, since each spatial circuit picks up one minus sign. In the color channel $z$ the temporal eigenvalues satisfy $\lambda^N=-z$, regardless of the separation between the cut at $N/2$ and the twist at $N-1$. Indeed the cyclic weighted shift has this $N$th power and a cyclic coordinate vector. The other channels replace $z$ by $1,z^{-1}$.

For spatial momentum $p=(p_0,p_1,p_2)$ put
$$
B=\sum_{j=0}^2(1-\cos p_j),\qquad S=\sum_{j=0}^2\sin^2p_j,\qquad
x=\frac{\lambda+\lambda^{-1}}2 .
$$
Here $S$ denotes the spatial sine sum only. Both $B,S$ are strictly positive since $N$ is even. For real temporal momentum $\lambda=e^{it}$, the Wilson operator on this spin block is
$$
W=B-x+i\sum_{j=0}^2\gamma_j\sin p_j+i\gamma_3\sin t,\qquad
H^2=W^*W=(B-x)^2+S+1-x^2=1+B^2+S-2Bx .
$$
Consequently $D^*D$ for the overlap operator is scalar on the four spin components, with value
$$
d_p(x)=\frac12\left(1+\frac{B-x}{\sqrt{1+B^2+S-2Bx}}\right)>0.
$$
The oriented Majorana vacuum is the nonnegative fourth root of $\det(D^*D)$. Thus each spin block contributes exactly one factor $d_p(x)$. Inversion of the temporal roots exchanges the two charged color channels without changing $x$. Up to the common strictly positive Wilson weight the physical vacuum kernel on the circle is therefore
$$
K(z)=A(1)A(z)^2,\qquad
A(z)=\prod_p\prod_{\lambda^N=-z}
d_p\left(\frac{\lambda+\lambda^{-1}}2\right).
$$
In particular $K(z)=K(1/z)$ and its Fourier coefficients on the unit circle are real and symmetric.

## The nearest singularity is on the negative axis

Let $x_p=(1+B^2+S)/(2B)$, $x_*=\min_p x_p$, and $R=\exp(N\operatorname{arcosh}x_*)$. Writing $q_j=1-\cos p_j$ yields
$$
x_p=1+\frac{1+2\sum_{i<j}q_iq_j}{2B}>1.
$$
For even $N\ge4$ we have $0<v=1-\cos(\pi/N)\le 1/3$,
since $\cos(\pi/N)\ge \sqrt2/2>2/3$. Each $q_i$ lies in $[v,2-v]$.
The corner $(2-v,v,v)$ is attained by the allowed spatial angles
$(\pi-\pi/N,\pi/N,\pi/N)$. In fact
$$
x_* = 1+\frac{1+8v-2v^2}{4+2v},
\qquad B>x_* \quad\text{at every minimizing triple}.
$$
To check this, put $t_i=q_i-v$, $L=2-2v$, $C=1-6v^2$ and
$J=\sum_{i<j}t_i t_j$. The numerator in the comparison with the corner is
$$
\begin{aligned}
D&=(2+v)(1+2\sum_{i<j}q_iq_j)-(1+8v-2v^2)B\\
 &= C(L-\sum_i t_i)+(4+2v)J,\\
L^2D&=C\left[\prod_i(L-t_i)+\prod_i t_i\right]+L[(4+2v)L-C]J\ge0 .
\end{aligned}
$$
All terms in the last line are nonnegative. If $B<2+v$, the first expression
in $t_i$ gives $D>0$. Also
$(2+v)-x_*=(3-2v+4v^2)/(4+2v)>0$.
[FlatEdge.lean](FlatEdge.lean) checks the interval estimate, the comparison
including the strict sign at equality, and evaluation at the corner.
For $N=2$ the only triple is $(1,1,1)$, giving $x_*=13/6<3=B$.

Continue the displayed product for $A$ using the principal square root. On $R^{-1}<|z|<R$ each root has $|\log|\lambda||<\operatorname{arcosh}x_*$, so
$$
\operatorname{Re}\frac{\lambda+\lambda^{-1}}2
\le \cosh(\log|\lambda|)<x_*.
$$
All radicands have strictly positive real part. Local choices of the roots permute under continuation, giving a single holomorphic product. At $z=+R$ none of the roots is positive real because $\lambda^N=-R$, so the strict real part inequality still holds and the product extends across $+R$.

At $z=-R$ exactly one temporal root is positive real, with $x=x_*$. Near this point use $x$ as the analytic coordinate for that root, so $z=-\exp(N\operatorname{arcosh}x)$ has nonzero derivative there. The other roots and the nonminimizing factors are regular. To rule out cancellation even by zeros of these regular factors, take $x=x_*-y^2$ with $y>0$. Each minimizing factor in $K$ at the positive root becomes
$$
d_p(x_*-y^2)^2=
\frac{(B-x_*+\sqrt{2B}\,y+y^2)^2}{8B\,y^2}.
$$
There are $m\ge1$ minimizing momenta. Their combined numerator after extracting $y^{-2m}$ has a nonzero constant term and logarithmic derivative at zero
$$
\sum_{p\,:\,x_p=x_*}\frac{2\sqrt{2B}}{B-x_*}>0.
$$
The other factors are analytic functions of $y^2$ and their product is not identically zero, since the product in the annulus is positive on the unit circle. Even if they vanish, removing a power $y^{2l}$ leaves an even analytic factor nonzero at zero. Hence the Laurent expansion in $y$ has nonzero coefficients at both $2l-2m$ and $2l-2m+1$. A holomorphic extension in $z$ would be even in $y$. This proves a genuine singularity at $-R$.

## Negative Fourier coefficients

Write $K(z)=\sum_{n\in\mathbb Z} a_n z^n$. The part with $n<0$ is analytic on $|z|>1/R$. The part with $n\ge0$ therefore has radius exactly $R$, a singularity at $-R$ and analytic continuation across $+R$.

In fact infinitely many $a_n$ for $n>0$ are negative. If they were eventually nonnegative, subtract the finitely many initial terms to obtain a power series $f$ with nonnegative coefficients $b_n$, the same radius and an analytic extension through $+R$. Choose $r<R$ sufficiently close to $R$ that the Taylor series at $r$ converges at a real $t>R$, using a disk of analyticity around $R$. Nonnegative summation then gives
$$
\sum_{j=0}^\infty \frac{f^{(j)}(r)}{j!}(t-r)^j
=\sum_{n=0}^\infty b_n\sum_{j=0}^n\binom nj r^{n-j}(t-r)^j
=\sum_{n=0}^\infty b_nt^n<\infty,
$$
contradicting the radius. This proof needs no asymptotic expansion of the Fourier coefficients.

Fix $n>0$ with $a_n<0$. For $\alpha_j=2\pi j/M$, $0\le j<M$, write $v_j=e^{-in\alpha_j}$. By continuity,
$$
\lim_{M\to\infty}\frac1{M^2}\sum_{j,k=0}^{M-1}
v_j\overline{v_k}K(e^{i(\alpha_j-\alpha_k)})=a_n<0 .
$$
Choose one finite $M$ making the sum strictly negative.

## Gauge-invariant localization

As in [FlatGram.md](FlatGram.md) choose two arbitrarily small noncommuting spatial winding holonomies on each shared slice $0,N$ by perturbing two links at a common base point in distinct spatial directions. Both slices are even, so their spatial links never enter `fermionLinks`. At this shared field $G_*$ the Wilson weights still agree and are strictly positive for all sampled pairs. The coarse vacua are unchanged. Denote the resulting physical scalar matrix including Wilson weights by $K^*_{jk}$. The sampled quadratic form is still strictly negative.

The closed-half gauge orbits of $(G_*,X_{\alpha_j})$ are disjoint. A gauge transformation fixing $G_*$ is a constant central sign on each boundary, so the temporal transporter $h(\alpha_j)$ can change only by sign. The angles are distinct modulo $2\pi$. For two points on these orbits with the same shared field the spliced scalar is exactly $K^*_{jk}$. Undo the first gauge transformation on the whole positive half, and the second reflected transformation on the negative interior. The possible mismatch is a constant central sign on each of the two temporal layers starting at $N,2N-1$. These signs cancel in plaquettes and disappear in adjoint links.

Choose invariant continuous nonnegative bumps $b_j(G,X)$ supported near these compact orbits and equal to $1$ on them, using the product Frobenius distance. By compactness and continuity near regular splices, their supports can be chosen so that every compatible pair in supports $j,k$ has scalar within $\epsilon$ of $K^*_{jk}$. Set
$$
A_j(G)=\int b_j(G,X)\,dX,\qquad
F(G,X)=\sum_j v_j b_j(G,X)\prod_{l\ne j} A_l(G)
$$
with normalized positive-link Haar measure. The $A_j$ are continuous, boundary gauge invariant and positive at $G_*$. The coefficient $F$ is continuous and gauge invariant. The real reflected numerator conditional on $G$, after cancellation of the common Berezin orientation, is bounded above by
$$
\left(\prod_l A_l(G)\right)^2
\left[\sum_{j,k}v_j\overline{v_k}K^*_{jk}
+\epsilon\left(\sum_j |v_j|\right)^2\right].
$$
Choose $\epsilon$ so that the bracket is negative. The integral over shared links is then strictly negative by Haar full support. The spliced integral agrees with the actual reflected numerator by `splice_haar` and `splice_mirror`. The oriented physical denominator is positive. This proves the assertion for every even $N\ge2$.

## Uniform size of the negative part on the same circle

Normalize the flat kernel by $K(1)$, its strictly positive diagonal value.
For any finite set of phases $z_j=e^{i\alpha_j}$ and complex coefficients $c_j$,
whenever $3072N^3(2/3)^N\le1$ we have
$$
\operatorname{Re}\sum_{j,k} c_j\overline{c_k}\frac{K(z_j/z_k)}{K(1)}
\ge -6144N^3(2/3)^N\left(\sum_j |c_j|\right)^2 .
$$
This controls even side-dependent samples and shows why the strict negative
directions above need not detect an obstruction for continuum tests.

**Isolating the small factors.** Keep $B,S$ for each spatial triple and write
$r=\sqrt{1+S}$, $A=1+B^2+S-2Bx$, $R_0=\sqrt A$.
The square root is principal. Split off a scalar factor from each temporal mode,
$$
d_p(x)=h_p(x)\begin{cases}1-x/r&B\le3/4,\\1&B>3/4.\end{cases}
$$
For $B\le3/4$, cancellation of $R_0^2-(B-x)^2=r^2-x^2$ gives
$$
 h_p(x)=\frac{r(r+x)}{2R_0(R_0+x-B)}
$$
where this quotient is regular. Elsewhere the original expression divided
by $1-x/r$ will be used. In particular the apparent singularity at $x=r$
is removable.

For a root $\lambda^N=-z$ put $x=(\lambda+\lambda^{-1})/2$ and
$w=r-\sqrt{r^2-1}\in(0,1]$. Then
$$
 1-x/r=\frac{(1-w\lambda)(1-w\lambda^{-1})}{1+w^2},\qquad
 \prod_{\lambda^N=-z}(1-x/r)=\frac{(1+w^N z)(1+w^N/z)}{(1+w^2)^N}.
$$
Indeed $\prod_{\lambda^N=-z}(X-\lambda)=X^N+z$ and inversion replaces $z$
by $1/z$. Put $u_p=w^N$ for $B\le3/4$ and $u_p=0$ otherwise.
The resulting normalized contribution of the two charged colors is
$$
 G(z)=\prod_p\left(\frac{(1+u_p z)(1+u_p/z)}{(1+u_p)^2}\right)^2 .
$$
It satisfies $0\le G(z)\le1$ for $|z|=1$. Each factor $1+u_p z_j\bar z_k$
preserves positivity of a Gram matrix under entrywise multiplication,
since the quadratic form becomes the sum of the old form on $c_j$
and $u_p$ times that form on $c_j z_j$. The reciprocal factor uses
$c_j\bar z_j$. This proves positive semidefiniteness of every sampled $G$.

**Analytic strip for the remaining modes.** Write $x=\cos t$ for complex
$t$ with $|\operatorname{Im}t|\le\log(3/2)$. Then
$|\cos t|,|\sin t|\le13/12<9/8$. Set $b=\operatorname{Re}x$.
For $0\le q_i\le2$,
$$
1+2\sum_{i<j}q_iq_j-\frac B2
=\frac{\prod_i(2-q_i)+\prod_i q_i+14\sum_{i<j}q_iq_j}{8}\ge0 .
$$
It follows that
$$
\operatorname{Re} A=1+2\sum_{i<j}q_iq_j+2B(1-b)
\ge\max(1,B/2)-B/4\ge1/2 .
$$
Thus $(\operatorname{Re}R_0)^2\ge\operatorname{Re} A$ and
$|R_0^{-1}|\le\sqrt2\le3/2$.
If $b\le7/8$ then $\operatorname{Re}A\ge1$.
If $B\ge3/4$ then $\operatorname{Re}R_0\ge1/2$ suffices.
In either case $\operatorname{Re}(R_0+B-x)\ge1/8$.
For $B\le3/4$ and $b\ge7/8$ the rationalized expression has
$\operatorname{Re}(R_0+x-B)\ge1/8$ and $\operatorname{Re}(r+x)\ge1$.
For $b\le7/8$ one has $\operatorname{Re}(r-x)\ge1/8$.

Consequently $h_p(\cos t)$ is nonzero and holomorphic on a neighborhood
of the closed strip. Its logarithm can be taken real on the real line,
hence periodic by uniqueness. For $b\le7/8$ or $B>3/4$ the derivative is
$$
 \partial_x\log h_p
 =\frac{-B/R_0-1}{R_0+B-x}+\frac{B}{A}
    +\frac{\mathbf1_{B\le3/4}}{r-x}.
$$
The last term is omitted throughout the $B>3/4$ case.
For $B\le3/4$ and $b\ge7/8$ it is
$$
 \partial_x\log h_p
 =\frac1{r+x}+\frac B A-\frac{1-B/R_0}{R_0+x-B}.
$$
As $0\le B\le6$, both bounds give
$$
 |\partial_x\log h_p|\le8(1+6\cdot3/2)+12+8=100,\qquad
 |(\log h_p(\cos t))'|\le128 .
$$

**Summing around the temporal circle.** Write
$\log h_p(\cos t)=\sum_{m\in\mathbb Z}\ell_{p,m} e^{imt}$.
Applying the Laurent expansion on $2/3<|e^{it}|<3/2$ and integrating
the derivative along the lower boundary for $m>0$ and the upper boundary for
$m<0$ gives
$$
 |m\ell_{p,m}|\le128(2/3)^{|m|}\quad(m\ne0).
$$
The vertical sides cancel by periodicity. The series is absolutely convergent
on the real axis. Summation over the temporal roots leaves exactly multiples
of $N$, since $\sum_{\lambda^N=-z}\lambda^{jN}=N(-z)^j$ and the other
powers sum to zero. For $|z|=1$ this yields
$$
\frac{K(z)}{K(1)}=G(z)\exp\left(\sum_p L_p(z)\right),\qquad
L_p(z)=2N\sum_{j\ge1}(-1)^j
  \left[\ell_{p,jN}(z^j-1)+\ell_{p,-jN}(z^{-j}-1)\right] .
$$
The $j$th summand, including $2N$, has modulus at most
$1024(2/3)^{jN}/j$. Summing both series gives
$$
 \left|\sum_p L_p(z)\right|
 \le\frac{1024N^3(2/3)^N}{1-(2/3)^N}\le3072N^3(2/3)^N.
$$
When the last bound is at most one, $|e^u-1|\le2|u|$ on $|u|\le1$ gives
a uniform entrywise error of at most $6144 N^3(2/3)^N$. Summing with
$|c_j||c_k|$ proves the stated estimate. Each fixed power of $N$ times the
entrywise bound tends to zero.

## Verification boundary

[FlatRadicand.lean](FlatRadicand.lean) proves the real radicand and
denominator estimates. [FlatPhase.lean](FlatPhase.lean) proves
positivity, normalization and perturbation control for the finite products.
[FlatTail.lean](FlatTail.lean) sums the harmonic estimates and proves
decay against each fixed power. [FlatCircle.lean](FlatCircle.lean)
combines these estimates starting at the displayed Fourier representation
and harmonic bounds. The spectral reduction, complex continuation, Fourier
coefficient estimates and gauge localization are analytic proofs here.

The uniform estimate is for the normalized flat holonomy matrix. The
gauge-invariant localization above uses neighborhoods whose size may
depend on the negative eigenvalue. No estimate on all nonflat backgrounds,
on general field insertions, or on the Wilson integral of the strip response
follows from this matrix estimate.
