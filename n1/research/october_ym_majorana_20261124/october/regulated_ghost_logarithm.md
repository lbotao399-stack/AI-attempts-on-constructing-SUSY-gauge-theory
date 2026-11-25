# Absolute ghost comparison and its logarithm

Put $u=|k|$, $s=\sum_{\substack{0\le j\le3\\\mathrm{lattice\ axes}}}(2-2\cos k_j)$, and let $C_A$ be the source adjoint Casimir. The transverse marks are $(\operatorname{coord}1,b)$ and the external momentum is $te_0$. For $0<u\le1$ the two raw second derivatives are

$$
\begin{aligned}
L(k)&=4C_A\left(-\frac{2\sin^2 k_1\cos k_0}{s^3}
+\frac{8\sin^2 k_1\sin^2 k_0}{s^4}\right),\\
U(k)&=4C_A\left(-\frac{2 k_1^2}{u^6}
+\frac{8 k_1^2k_0^2}{u^8}\right).
\end{aligned}
$$

Indeed $q(t)=s+2(\cos k_0-\cos(k_0+t))$ has
$q(0)=s$, $q'(0)=2\sin k_0$ and $q''(0)=2\cos k_0$. Twice differentiating $4 C_A\sin^2k_1/(s q(t))$ gives $L$.
The source continuum bubble $\operatorname{tr}\mathrm{haloC}$ gives $U$ by `determinant_channels`.

The Taylor remainder $|x-\sin x|\le |x|^3/6$ gives
$|\sin^2x-x^2|\le |x|^4/3$. By $2-2\cos x=4\sin^2(x/2)$,
$|s-u^2|\le4u^4/12=u^4/3$, hence $s\ge u^2/2$.
Set $w=u^2/s$, $a_i=k_i^2/u^2$, $p_i=\sin^2 k_i/u^2$.
Then $0<w\le2$, $|w-1|\le u^2$, $0\le a_i,p_i\le1$,
$|p_i-a_i|\le u^2$, and $|1-\cos k_0|\le u^2$.
The geometric sums give
$|w^3-1|\le7u^2$ and $|w^4-1|\le15u^2$.
Consequently,

$$
\begin{aligned}
|p_1\cos k_0\,w^3-a_1|&\le(7+1+1)u^2,\\
|p_1p_0 w^4-a_1 a_0|&\le(15+1+1)u^2,\\
|L(k)-U(k)|&\le4|C_A|u^{-4}(2\cdot9+8\cdot17)u^2
=616|C_A|u^{-2}.
\end{aligned}
$$

Let $B_\mu(k)$ be the regulated color trace differentiated twice in $t$.
On $0<\mu\le r\le R\le1$, the regulator estimate and the angular volume $2\pi^2$ give

$$
\begin{aligned}
\int_{r<|k|\le R}|B_\mu(k)-U(k)|\,d^4 k
&\le616|C_A|\pi^2(R^2-r^2)
+\tfrac1{10} C_G\pi^2\mu^{20}(r^{-20}-R^{-20}).
\end{aligned}
$$

For uniform direction $n\in S^3$, the source angular identities give
$\langle n_1^2\rangle=1/4$ and
$\langle n_1^2 n_0^2\rangle=1/24$.
Thus $\langle u^4 U(un)\rangle=4 C_A(-2/4+8/24)=-2C_A/3$.
The ghost bubble enters the kinetic tally with $+1/2$ and
$\mathrm{cartWeight}=(2\pi)^{-4}$. Therefore,

$$
\begin{aligned}
\frac{1}{2(2\pi)^4}\int_{r<|k|\le R}U(k)\,d^4k
&=-\frac{C_A}{24\pi^2}\log(R/r),\\
\left|\frac{1}{2(2\pi)^4}\int_{r<|k|\le R}\Re B_\mu(k)\,d^4k
+\frac{C_A}{24\pi^2}\log(R/r)\right|
&\le \frac{77|C_A|}{4\pi^2}(R^2-r^2)
+\frac{C_G\mu^{20}}{320\pi^2}(r^{-20}-R^{-20}).
\end{aligned}
$$

For fixed $0<R\le1$ and $r=\mu\downarrow0$ the error is bounded. Division by
$\log(R/\mu)$ gives the normalized bare ghost coefficient
$-C_A/(24\pi^2)$. The source vector coefficient is
$-10C_A/(24\pi^2)$, and their sum is $-11C_A/(24\pi^2)$.

[Regulated ghost proof](OctoberGhostContinuum.lean) · [Six kernel checks](ghost_logarithm_replay.json) · [October determinant weights](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L158-L183) · [October angular integral](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L326-L336)
