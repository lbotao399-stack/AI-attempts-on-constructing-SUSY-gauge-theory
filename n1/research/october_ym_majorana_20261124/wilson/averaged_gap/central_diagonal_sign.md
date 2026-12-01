# The positive Ward endpoint from four central diagonal correlations

Issue 149, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex calculation on `d06905f5f587f6615a4b366ca3eb1309f41828cd`. At bare mass $m=1/2592$ use the two original electric–magnetic Gram matrices $G_\sigma(t)$ in temporal spin $\sigma=\pm1$, integrated over the unrestricted thermal ensemble at $t=N/3$. Let $x_0$ be the square root of the plus-spin electric-to-magnetic diagonal ratio, and $y_0$ the square root of the minus-spin magnetic-to-electric ratio. Along $3\mid N$, $g^2=K/\log N$ with fixed $K>0$, either nonpositive Ward product requires
$$
 \max(x_0^2,y_0^2)\ \ge\ 3-2\sqrt2-C_m/\ell,
 \qquad \ell=\lfloor\beta^p\rfloor,\quad 0<p<1/144,\quad \beta=4/g^2.
$$
More generally, $\limsup y_0<1$ and $\limsup x_0(2+y_0)<1$ imply strict positivity of both original products for every sufficiently large period. Only four diagonal readings at the single physical cut enter these conditions.

**Transfer estimate.** Put $M=\log(1+m)$ and $D_\sigma=-\partial G_\sigma(t)$ for the original centered difference. For each unit plane vector, its Gram at $t$ dominates $c_m g^2\ell^{-6}e^{-Mt}160^{-(t-\ell)/\ell}$ by the [physical matrix floor (4)](positive_mass_ribbon_window.md). The two-sheet upper bounds at $t\pm\lfloor N/7\rfloor$ are uniform in that vector. The [tilted second-moment inequality](central_plane_ward_spectrum.md) consequently applies in every direction with the same $C_m$, giving the Hermitian form inequalities
$$
 (\sinh M-C_m/\ell)G_\sigma(t)\ \preceq\ D_\sigma
 \ \preceq\ (\sinh M+C_m/\ell)G_\sigma(t).
$$
In particular all four central diagonals and both derivative matrices are strictly positive for large periods. For the full source $F=E+B$, the sum of the electric and magnetic sources, let $p_\sigma$ denote its central square and $r_\sigma=-\partial p_\sigma/p_\sigma$. Write $x,y$ for the amplitude ratios defined above with $D_\sigma$ in place of $G_\sigma$. With $H=(\sinh M+C_m/\ell)/(\sinh M-C_m/\ell)$ one has
$$
 x\le\sqrt H\,x_0,\qquad y\le\sqrt H\,y_0,\qquad r_+/r_-\le H.
$$

**Finite sign test.** In the inner product supplied by $D_\sigma$, let $z_\sigma$ be the real pairing of $E$ with $F$. Thus the electric fraction is $z_\sigma/(p_\sigma r_\sigma)$. Suppose $x,y<1$. For the plus spin write $c$ for the real electric–magnetic pairing divided by the product of their norms. Cauchy–Schwarz gives $-1\le c\le1$. The electric fraction is $(x^2+xc)/(1+x^2+2xc)$. Its derivative in $c$ is $x(1-x^2)/(1+x^2+2xc)^2$. Applying the same calculation to the magnetic fraction in the minus spin yields
$$
 -\frac{x}{1-x}\le\frac{z_+}{p_+r_+}\le\frac{x}{1+x},\qquad
 \frac1{1+y}\le\frac{z_-}{p_-r_-}\le\frac1{1-y}.
$$
For the original Ward numerator $P$, fitting determinant $\widehat\delta$ and signed vacuum $Z_N$, insert the two intervals into the [ordered two-history identities (1)](ward_polarization_projection.md). This gives
$$
 \frac{P}{2Z_N^2p_+p_-r_+r_-}\ge\frac{1-xy}{(1+x)(1+y)},\qquad
 \frac{\widehat\delta}{2Z_N^2p_+p_-}\ge\frac{r_-}{1+y}-\frac{r_+x}{1-x}.
$$
The numerator bound is attained for parallel source vectors in both abstract Gram matrices. The determinant bound is attained for antiparallel sources in plus and parallel sources in minus. Positive definite matrices approach these rank-one extremizers. The resulting exact worst-case threshold for a strictly positive determinant margin is $x[1+(r_+/r_-)(1+y)]<1$. Equivalently, the four central readings suffice whenever $\sqrt H\,y_0<1$ and $\sqrt H\,x_0[1+H(1+\sqrt H\,y_0)]<1$.

Under this strict determinant condition the signed fitted mass satisfies
$$
 \frac{r_+r_-(1-xy)}{r_-(1+x)+r_+x(1+y)}
 \ \le\ \frac{P}{\widehat\delta}\ \le\
 \frac{r_+r_-(1+xy)}{r_-(1-x)-r_+x(1+y)} .
$$
Indeed the ratio of the plus to the minus electric fraction lies between $-x(1+y)/(1-x)$ and $x(1+y)/(1+x)$. As a function of that ratio $w$ the fit is $r_+r_-(1-w)/(r_-+r_+w)$, decreasing on this interval.

Finally, put $s=\max(x_0,y_0)$. The increasing polynomial $\sqrt H\,s(1+H+H^{3/2}s)$ equals one at a unique positive root. At $H=1$ that root is $\sqrt2-1$ with derivative in $s$ equal to $2\sqrt2$. Since $H-1$ is bounded in absolute value by $C_m/\ell$, the root differs from $\sqrt2-1$ by at most $C'_m/\ell$. Below it both finite sign conditions hold for large periods. Squaring yields the stated necessary bound. The values of the four integrated diagonals on the running family remain open. [Independent AI review](central_diagonal_sign_review.md)
