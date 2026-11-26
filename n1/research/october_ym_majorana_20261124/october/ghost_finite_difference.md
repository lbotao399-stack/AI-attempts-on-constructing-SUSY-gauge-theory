# The ghost bubble at the three measured momenta

For a simple gauge group with adjoint Casimir $C_A$, let $F(t,k)$ be the real trace of the bare regulated ghost bubble at internal momentum $k$, external momentum $te_0$, and fixed transverse color in direction 1. At side $n\ge26$, put $h=2\pi/n$ and $\rho=\max(h,\mu)$ for $0<\mu\le 1/4$. The sums run over the $n^4$ distinct source grid points in $(-\pi,\pi]^4$. The real ghost-bubble contribution to the source's second difference of transverse modes is

$$
\frac{1}{2n^4}\sum_{\substack{k\\\mathrm{grid}}}
\frac{F(2h,k)-2F(h,k)+F(0,k)}{h^2}.
$$

The factor $1/2$ is the transverse-mode normalization. The ghost determinant sign and the minus sign of its bubble give the positive sign. [Three measured modes](OctoberSecondOrderSlope.lean#L48-L57) · [Determinant weights](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L154-L179)

Write $\mathrm{stone}(k)=4\sum_{\substack{i=0,\ldots,3\\\mathrm{lattice\ axes}}}\sin^2(k_i/2)$ and $s=(\mathrm{stone}(k)+\mu^2)^{1/2}$. The source trace has a factor $\sin^2 k_1$. At every grid point where this factor is nonzero, $|k_1|\ge h$. For $q=k+te_0$ and $|t|\le2h$,

$$
s,\sqrt{\mathrm{stone}(q)+\mu^2}\ \ge 2|\sin(k_1/2)|\ge 2h/\pi,\qquad
\left|\sqrt{\mathrm{stone}(q)+\mu^2}-s\right|
\le |e^{it}-1|\le2h .
$$

The second inequality follows from the reverse triangle inequality on the vector with entries $e^{ik_i}-1$ and last entry $\mu$. Put $a=\mu^2/s^2$ and $v=(\mathrm{stone}(q)+\mu^2)/s^2$. Then $0\le a\le1$, $a\le v$, and $(1+\pi)^{-2}\le v\le(1+\pi)^2$. The exact source formula becomes

$$
F(t,k)=\frac{4C_A\sin^2 k_1}{s^4}H(a,v),\qquad
H(a,v)=
\frac{\bigl(1-a^{10}v^{-1}(1+v^{-1}+v^{-2})(1+v^{-3}+v^{-6})\bigr)^2}
{(1-a+a^{10})(v-a+a^{10}v^{-9})}.
$$

The first denominator factor is positive throughout the compact parameter set. The second is positive when $v>a$, and at $v=a>0$ equals $a$. Thus $M$, the maximum of $|\partial_v^jH|$ on that set for $1\le j\le4$, is finite. [Exact two-vertex trace](OctoberBareGhostBubble.lean#L12-L23) · [Regulator symbols](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/Spectral/RealGap.lean#L426-L429)

The first four $t$-derivatives of $s^2v$ are $2\sin q_0,\,2\cos q_0,\,-2\sin q_0,\,-2\cos q_0$. Since $s^2\le17$, $|\sin q_0|\le\sqrt{\mathrm{stone}(q)}$, and $\sin^2 k_1\le s^2$, put $U=2(1+\pi)$ to obtain

$$
|s v'|\le U,\qquad |s^2 v''|\le2,\qquad
|s^3v'''|\le2\sqrt{17},\qquad |s^4v''''|\le34.
$$

Applying the chain rule four times gives

$$
|\partial_t^4 F(t,k)|\le K s^{-6},\qquad
K=4|C_A|M\bigl(U^4+12U^2+12+8\sqrt{17}\,U+34\bigr).
$$

Zero transverse factors contribute identically zero. Reflection $k_0\mapsto-k_0$ permutes the grid modulo $2\pi$, and $F(-t,k)=F(t,(-k_0,k_1,k_2,k_3))$. Hence the finite average is even for every real $t$. For any even $C^4$ function $g$, the difference between $[g(2h)-2g(h)+g(0)]/h^2$ and $g''(0)$ has modulus at most

$$
\frac{\sup_{|t|\le2h}|g''''(t)|}{2h^2}
\int_0^h\int_0^h (u+w)^2\,du\,dw
=\frac{7h^2}{12}\sup_{|t|\le2h}|g''''(t)|.
$$

For $|k|<\rho$, there are at most $(3\rho/h)^4$ points and each contributing point has $s\ge2\rho/\pi$. For $R\le|k|<2R$, $R=2^j\rho$, $j\ge0$, there are at most $(5R/h)^4$ points and $s\ge2R/\pi$. Summing $R^{-2}$ over these dyadic shells gives $4/(3\rho^2)$. Therefore

$$
\left|\frac{1}{2n^4}\sum_{\substack{k\\\mathrm{grid}}}
\left(\frac{F(2h,k)-2F(h,k)+F(0,k)}{h^2}-\partial_t^2F(0,k)\right)\right|
\le
\frac{7K}{24(2\pi)^4}\left(\frac\pi2\right)^6
\left(81+\frac{2500}{3}\right)\frac{h^2}{\rho^2}.
$$

Adding the sampled-derivative bound gives a constant $C$ independent of $n,\mu$ such that

$$
\left|\frac{1}{2n^4}\sum_{\substack{k\\\mathrm{grid}}}
\frac{F(2h,k)-2F(h,k)+F(0,k)}{h^2}
+\frac{C_A}{24\pi^2}\log(1/\rho)\right|\le C .
$$

Consequently the measured ghost bubble divided by $\log(1/\rho)$ tends to $-C_A/(24\pi^2)$ along every joint limit $\mu\downarrow0$, $n\to\infty$. [Sampled Taylor derivative and uniform shell remainder](ghost_grid_scale_scope_review.md)
