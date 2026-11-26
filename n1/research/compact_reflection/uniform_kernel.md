# Exact bounds for the two reflected time separations

For period $N$ let $c_N(d)$ be the real temporal covariance coefficient at separation $d$ of the second time difference of the native spatial-link mode. For the unit-coupling transverse Hessian $H_g(k)$ on the time axis put $x=4\sin^2(k/2)$, $h(k)=H_g(k)/x$ with $h(0)=1$, and $G(k)=x/h(k)$. The zero mode contributes $G(0)=0$. With the lattice Fourier normalization,

$$
c_N(d)=\frac1N\sum_{\substack{j=0,\ldots,N-1\\ \mathrm{temporal\ momenta}}}
G(2\pi j/N)\cos(2\pi j d/N).
$$

For every $N\ge9$ divisible by three and every even nonnegative unit-integral Craig bump $\beta$ supported on $[-1/8,1/8]$,

$$
c_N(3)<-\frac1{20},\qquad c_N(4)<-\frac1{100}.
$$

## 1. Image bounds and a twelve-site check

On $0\le k\le\pi$ write $r_n=x/(k+2\pi n)^2$ for temporal reciprocal image $n$, with $r_0(0)=1$. The exact native axis formula at unit stabilizer coefficient gives

$$
h(k)=x^2+\sum_{\substack{n\in\mathbb Z\\ \mathrm{reciprocal\ images}}}
 f(r_n)\widehat\beta(k+2\pi n)^2,\qquad
 f(r)=r^{10}(3-2r^2)^2 .
$$

Every $r_n$ lies in $[0,1]$. Parseval for the Fourier series of $e^{ikt}$ on $[-1/2,1/2]$ gives $\sum_{n\in\mathbb Z,\,\mathrm{images}}r_n=1$. Since
$\frac{d}{dr}[r^{9/2}(3-2r^2)]=r^{7/2}(27/2-13r^2)\ge0$, one has $f(r)\le r$. Hence $x^2\le h(k)\le x^2+1$, and, for $x>0$,

$$
\frac{x}{1+x^2}\le G(k)\le \frac1x.
$$

For the following $N=12$ calculation write $G[x]$ for $G(k)$ at $x=4\sin^2(k/2)$ on $[0,\pi]$. Pair the conjugate temporal momenta. Then

$$
\begin{aligned}
12c_{12}(3)
 &=-2G[1]+2G[3]-G[4]
 \le-1+\frac23-\frac4{17}=-\frac{29}{51},\\
12c_{12}(4)
 &=-G[2-\sqrt3]-G[1]+2G[2]-G[3]-G[2+\sqrt3]+G[4]\\
 &\le-\frac14-\frac12+1-\frac3{10}-\frac14+\frac14=-\frac1{20}.
\end{aligned}
$$

Here $(2\pm\sqrt3)/(1+(2\pm\sqrt3)^2)=1/4$. These hand bounds prove strict negativity on this torus. [Native axis reconstruction and image formula, §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7dd2f9a/n1/research/continuum_20261123/native_transfer.md)

## 2. Uniform enclosures on temporal subintervals

For nonzero images, $|k+2\pi n|\ge(2|n|-1)\pi$ and $|\widehat\beta|\le1$. The integral test gives $\sum_{j\ge1,\,\mathrm{positive\ images}}(2j-1)^{-20}\le1+1/38$. Thus their total is bounded by

$$
18(4/\pi^2)^{10}(1+1/38)<20\big(4/(333/106)^2\big)^{10}.
$$

Write this last rational number as $A$. For the zero image,
$\cos(k/8)\le\widehat\beta(k)\le1$ because the even bump is a probability density. The function $r_0=(\sin(k/2)/(k/2))^2$ decreases since $\sin y-y\cos y=\int_0^y t\sin t\,dt\ge0$ for $0\le y\le\pi/2$. The derivative $f'(r)=r^9(3-2r^2)(30-28r^2)$ is nonnegative on $[0,1]$.

Divide $u=k/\pi\in[0,1]$ into $M=384$ equal intervals. For endpoints $u_-,u_+$ use $x_\pm=4\sin^2(\pi u_\pm/2)$ and $r_\pm=r_0(\pi u_\pm)$. Positivity and the endpoint monotonicities give

$$
\frac{x_-}{x_+^2+f(r_-)+A}
\ \le\ G(\pi u)\ \le\frac{x_+}{x_-^2+f(r_+)\cos^2(\pi u_+/8)} .
$$

At $u_-=0$ use $r_-=1$. The upper denominator is strictly positive, including on the first interval. For $d=3,4$ the extrema of $\cos(d\pi u)$ within each interval occur at its endpoints, since $d\mid384$. Multiplying the two enclosures, including the sign of each cosine endpoint, gives a rational lower and upper bound $L_j,U_j$ for $G(\pi u)\cos(d\pi u)$ on interval $j$.

The replay uses the bounds $333/106<\pi<355/113$. It checks both by $\pi=16\arctan(1/5)-4\arctan(1/239)$ and alternating rational partial sums. Machin's identity follows by applying the tangent doubling formula twice to $\arctan(1/5)$, giving $\tan(4\arctan(1/5))=120/119$, then subtracting $\arctan(1/239)$ to obtain tangent one in $(0,\pi/2)$. Reduce the cosine arguments by evenness, reflection and periodicity. On $0\le y\le\pi/2$, Taylor partial sums through degrees $14$ and $12$ bound $\cos y$ below and above. Evaluate the first at the upper rational argument and the second at the lower rational argument, using monotonicity of cosine (the endpoint enclosures used here lie within $[0,\pi]$). Round lower endpoints down and upper endpoints up on the $10^{-10}$ grid. These rational operations give

$$
\begin{array}{c|c|c}
d&M^{-1}\sum_{j,\mathrm{intervals}}L_j&M^{-1}\sum_{j,\mathrm{intervals}}U_j\\ \hline
3&-133591547773/1920000000000&-22293958627/384000000000\\
4&-1194625883/38400000000&-5748134707/320000000000 .
\end{array}
$$

## 3. The finite Fourier sums

Fold the $N$ equally spaced circle momenta onto $[0,1]$ by $u=|k|/\pi$. Let $n_j$ be the multiplicity in the subinterval $[j/M,(j+1)/M)$, including $1$ in the last interval. Its two preimage arcs on the circle have total normalized length $1/M$. A half-open arc of normalized length $l$ contains either $\lfloor Nl\rfloor$ or $\lceil Nl\rceil$ momenta. In the first and last folded intervals the two arcs meet at a reflection fixed point. Their union is a single open or closed arc whose count differs from its length times $N$ by at most one. In all cases $|n_j/N-1/M|\le2/N$. Consequently

$$
c_N(d)\le M^{-1}\sum_{j,\mathrm{intervals}}U_j+
\frac2N\sum_{j,\mathrm{intervals}}|U_j|.
$$

For targets $-1/20$ and $-1/100$, respectively, the right side is strictly below target for $N\ge20545$ and $N\ge20794$, respectively. The replay checks all smaller multiples of three from $9$. Its exact counts use the first nonnegative representative in interval $j$, namely $s_j=\lceil jN/(2M)\rceil$ for $0\le j<M$, with endpoint $s_M=\lfloor N/2\rfloor+1$. Count $2(s_{j+1}-s_j)$, subtract one from the first interval for zero, and subtract one from the last interval for even $N$ for the Nyquist momentum. The largest values of $N^{-1}\sum_{j,\mathrm{intervals}} n_j U_j$ in these two finite searches are

$$
-\frac{417361423}{7500000000}\quad(N=9,\ d=3),\qquad
-\frac{1992499559}{120000000000}\quad(N=12,\ d=4).
$$

Replay with `python3 -I -B uniform_kernel.py`. Derivation and rational enclosure by the independent Codex kernel reviewer. The bound is uniform in $N$ for the leading Gaussian coefficient.
