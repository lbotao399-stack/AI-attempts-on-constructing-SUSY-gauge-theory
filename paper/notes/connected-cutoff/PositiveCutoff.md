# A smooth positive-type plaquette cutoff on SU(2)

This analytic construction uses the operator norm of `Paper.Target` and the Haar probability measure of `Paper.Haar`. Choose any fixed $0<\delta\le 1/1000$, smaller if needed for the index bound. Define a central bump and its normalized autocorrelation by

$$
\begin{aligned}
p(x)&=\begin{cases}
\exp\!\left(-\dfrac{\delta^2/8}{x-1+\delta^2/8}\right),&x>1-\delta^2/8,\\
0,&x\le 1-\delta^2/8,
\end{cases}\\
b(h)&=p\left(\tfrac12\operatorname{Re}\operatorname{Tr}h\right),\qquad
D=\int b(h)^2\,dh,\\
\eta(g)&=D^{-1}\int b(h)b(g^{-1}h)\,dh.
\end{aligned}
$$

All derivatives of $p$ vanish at the join, since every inverse power of the positive distance to the join is dominated by the exponential. Since $b(1)=e^{-1}$, continuity and positive Haar measure of open sets give $D>0$. Thus $\eta(1)=1$ and $\eta\ge0$ pointwise. For $h\in SU(2)$, Cayley–Hamilton gives $h+h^*=\operatorname{Re}\operatorname{Tr}(h)\,\mathbf{1}_2$, hence

$$
\|h-1\|_{\rm op}^2=2-\operatorname{Re}\operatorname{Tr}h.
$$

Consequently $b(h)>0$ implies $\|h-1\|_{\rm op}<\delta/2$. If $\eta(g)>0$, some $h$ satisfies both bump inequalities, so

$$
\|g-1\|_{\rm op}\le \|g^{-1}h-1\|_{\rm op}+\|h-1\|_{\rm op}<\delta .
$$

## The real trace function, including its endpoint

Identify $SU(2)$ with the unit quaternions by $h=x\,\mathbf{1}_2+i\sum_{j=0}^2 y_{j+1}\sigma_j$, using the Pauli matrices of `Paper.Step01`. Haar probability becomes uniform surface probability on $S^3$, since multiplication is orthogonal. Half the trace of $g^{-1}h$ is the Euclidean inner product of the two unit vectors. Rotate the imaginary axes so the vector of $g$ is $(z/2,q,0,0)$, with $z=\operatorname{Re}\operatorname{Tr}g$ and $q=\sqrt{1-z^2/4}$. The projection of Haar probability onto $(x,y_1)$ is uniform on the unit disk. Indeed the parametrization $(x,y,\sqrt{1-x^2-y^2}\cos v,\sqrt{1-x^2-y^2}\sin v)$ has surface element $dx\,dy\,dv$, and the sphere has area $2\pi^2$. Therefore

$$
\begin{aligned}
D&=\frac2\pi\int_{-1}^1 p(x)^2\sqrt{1-x^2}\,dx,\\
F(z,q)&=\frac1{\pi D}\int_{x^2+y^2\le1} p(x)p(zx/2+qy)\,dx\,dy,\\
k(z)&=F(z,\sqrt{1-z^2/4}),\qquad -2\le z\le 2,\\
\eta(g)&=k(\operatorname{Re}\operatorname{Tr}g).
\end{aligned}
$$

The fixed integration disk makes $F$ smooth on $\mathbb R^2$. Reflection of $y$ makes it even in $q$. For every smooth even $F$ the derivative along this curve, on $-2<z<2$, is obtained by replacing $F$ with

$$
\partial_z F(z,q)-\frac z4\int_0^1 \partial_q^2 F(z,tq)\,dt .
$$

Indeed $dq/dz=-z/(4q)$ and $\partial_q F(z,0)=0$. The displayed operation preserves smoothness and evenness. Iterating gives continuous left limits of every derivative at $z=2$. The fundamental theorem of calculus identifies them with the successive one-sided derivatives there. Near $-2$ the function vanishes by the support bound, so extend it by zero to the left.

For the global smooth witness required by `IsCutoff.smooth`, let $a_j=k^{(j)}(2^-)$ and choose a smooth $\chi$ supported on $[-1,1]$ and equal to one near zero. For $s>0$ set

$$
k(2+s)=\sum_{j=0}^{\infty}\frac{a_j}{j!}s^j\chi(\lambda_j s).
$$

Take $\lambda_0=1$. For $j\ge1$ choose $\lambda_j\ge 2^j$ large enough that, for every $0\le m<j$,

$$
\frac{|a_j|}{j!}\lambda_j^{m-j}
\left\|\frac{d^m}{du^m}(u^j\chi(u))\right\|_\infty\le 2^{-j}.
$$

These are finitely many negative powers of $\lambda_j$. Each differentiated series converges uniformly on $s\ge0$ and its $m$th derivative at zero is exactly $a_m$. The two sides therefore give a single $C^\infty(\mathbb R)$ witness. Values above trace two never enter the weight.

## Positive type of the full Wilson factor

For any finite $g_i\in SU(2)$ and complex $v_i$, left invariance gives

$$
\sum_{i,j}\overline{v_i}v_j\eta(g_i^{-1}g_j)
= D^{-1}\int\left|\sum_j v_j b(g_j^{-1}h)\right|^2dh\ge0 .
$$

Let $u_j\in S^3$ be the real unit vector of $g_j$. The Wilson factor is $e^{\beta u_i\cdot u_j}$ at $g_i^{-1}g_j$. For $\beta\ge0$, expanding this exponential yields the exact positive-type identity

$$
\sum_{i,j}\overline{v_i}v_j W_\beta(g_i^{-1}g_j)
=\frac1D\sum_{n=0}^\infty\frac{\beta^n}{n!}
\int\left\|\sum_j v_j b(g_j^{-1}h)\,u_j^{\otimes n}\right\|^2dh\ge0,
\qquad
W_\beta(g)=e^{(\beta/2)\operatorname{Re}\operatorname{Tr}g}\eta(g).
$$

The tensor norm is on the complexified Euclidean tensor power, with $u^{\otimes 0}=1$. The series is dominated by $e^\beta(\sum_j|v_j|)^2/D$ since $0\le b\le1$. This proves the gauge-weight input for the fixed smooth plaquette law. The auxiliary plateau used in `hard_finite` stays separate. Reflection positivity for the marked gluino functional still requires the fermionic comparison.

## Trace extension in Lean

[GramAdmissible](GramAdmissible.lean) uses the ambient matrix smoothness of
the Haar integral directly. [GramTurn](GramTurn.lean) gives a curve with

$$
g(t)=\frac1{1+t^2}\begin{pmatrix}1-t^2&2t\\-2t&1-t^2\end{pmatrix},
\qquad \operatorname{Re}\operatorname{tr}g(t)=2\frac{1-t^2}{1+t^2}.
$$

Thus $u(t)=\eta(g(t))$ is smooth and even. For $x>0$,

$$
\frac{d}{dx}u(\sqrt x)
=\frac{u'(\sqrt x)}{2\sqrt x}
=\frac12\int_0^1 u''(s\sqrt x)\,ds .
$$

[GramRadial](GramRadial.lean) proves the right derivative at zero as
well, and iterates this procedure. [GramJetPiece](GramJetPiece.lean)
and [GramBorel](GramBorel.lean) realize the resulting jet by a single
smooth function. [GramGlue](GramGlue.lean) matches all its left derivatives
to the right derivatives. [GramSquare](GramSquare.lean) therefore gives
$h\in C^\infty(\mathbb R)$ with $h(t^2)=u(t)$.

Let $s$ be Mathlib's smooth transition, zero below zero and one from
one onwards. [GramTrace](GramTrace.lean) uses the global smooth function

$$
F(z)=h\!\left(\frac{2-z}{2+z s(z)}\right).
$$

Its denominator is at least two. On $1\le z\le2$ the argument is
$t^2=(2-z)/(2+z)$, so $F$ agrees with the original trace profile.
The endpoint criterion in [GramCutoff](GramCutoff.lean) completes the
extension. The auxiliary function $F$ leaves all physical values unchanged.
