# Finite part of the measured Wilson determinant

For the fixed bare Wilson family of the October construction and a simple gauge group, write $Q_\mu(k)$ for the real determinant-weighted transverse Taylor jet $\operatorname{Re}\mathrm{keelRay}$ at internal momentum $k$. Its integral $\alpha(\mu)$ over the centered cube uses $d^4k/(2\pi)^4$. The corresponding three-mode reading is $M_{n,\mu}$. There is a constant $c_0$ with the following bound, uniform in the color and the matched top path when $0<h=2\pi/n\le\mu\le1/4$:

$$
\left|M_{n,\mu}+G.\mathrm{slopeConstant}\log(1/\mu)-c_0\right|
\le C\bigl(\mu^2+h^2/\mu^2\bigr).
$$

[Source integral and determinant weights](OctoberMomentumShell.lean) · [Finite reading](OctoberWilsonGrid.lean) · [Color identity](OctoberFundedColor.lean)

The finite measured coefficient is identical for every unit basis color at every allowed side. At fixed regulator the grid limit therefore gives the same integral for every color. Successive subtraction and division by the displayed asymptotic orders gives identical finite parts and higher coefficients. [Finite color equality](OctoberFundedColor.lean) · [Grid limit](OctoberBareJetGrid.lean)

**Convergent integrals.** For $0<r\le1$ and $0\le\lambda\le1$, set

$$
H(r,\lambda)=\frac{1}{(2\pi)^4}\int_{S^3}r^4 Q_{r\lambda}(r\omega)\,d\Omega .
$$

Here $Q_0(k)$ for $k\ne0$ uses the unregulated symbols, and $d\Omega$ is surface area. The following boundary values are smooth extensions. To see this, insert $p=r\tau e_0$ and $k=r\omega$ before taking the two external derivatives. Each scalar inverse contributes a factor $r^{-2}$. For either shifted argument write $v=\omega\pm\tau e_0$. For $|\tau|\le1/4$ the function

$$
r^{-2}\mathrm{stone}(rv)
=\sum_{\substack{i=0,\ldots,3\\\mathrm{lattice\ axes}}}
v_i^2\left(\frac{\sin(rv_i/2)}{rv_i/2}\right)^2
$$

extends smoothly and has a common positive lower bound on $|r|\le1$, $\omega\in S^3$. Use the value 1 for the quotient at zero. The denominator of the scaled inverse is this function plus $\lambda^{20}(r^{-2}\mathrm{stone}(rv)+\lambda^2)^{-9}$. Each fixed unregulated one-leg vertex is smooth and vanishes at zero momenta, so its evaluation on these rays divided by $r$ extends smoothly. Each unregulated two-leg vertex is smooth. After removing these powers, every regulator correction to the inverse, one-leg or two-leg factor contains $\lambda^{20}$ times a smooth function. In the two-leg factor an ordered term contains $r^{-2}$ from its regulator coefficient and $r^2$ from its two one-leg vertices. In particular $r^2$ times each undifferentiated bubble or tadpole trace extends smoothly in $(r,\lambda,\omega,\tau)$. Since $\partial_t^2=r^{-2}\partial_\tau^2$, this gives $H$ and

$$
H(r,\lambda)-H(r,0)=\lambda^{20}J(r,\lambda)
$$

with smooth $J$. Substituting $\omega\mapsto-\omega$ and using evenness of the regulator in its mass gives evenness in signed $r$ of $H$ and $J$. The known angular mean of the massless pole gives $H(0,0)=-G.\mathrm{slopeConstant}$. [Bare regulator symbols](wilson_regulator_pole_reconstruction.md) · [Ordered insertions](OctoberBareTadpoleInsertions.lean) · [Polar coefficient](OctoberDeterminantChannels.lean)

For the inner ball put

$$
I(\mu)=\frac{1}{(2\pi)^4}\int_{|u|\le1}\mu^4 Q_\mu(\mu u)\,d^4u .
$$

Here scale the external variable by $\mu$ as well. The scaled scalar denominator at $u\pm\tau e_0$ is $x+(1+x)^{-9}$ with $x=\mu^{-2}\mathrm{stone}(\mu(u\pm\tau e_0))\ge0$. It stays positive including $u=0$. The same divisions by $\mu$ for the fixed one-leg vertices give a smooth extension in signed $\mu$ on a compact neighborhood of zero. Reflection $u\mapsto-u$ makes $I$ even. Outside the unit ball all vacuum denominators are separated from zero. The integrated difference between $Q_\mu$ and $Q_0$ there is bounded by $C\mu^{20}$.

The finite part is

$$
\begin{aligned}
c_0={}&\frac{1}{(2\pi)^4}\int_{\substack{k\in(-\pi,\pi]^4\\ |k|>1}}Q_0(k)\,d^4k+I(0)\\
&+\int_0^1\frac{H(r,0)-H(0,0)}{r}\,dr
+\int_0^1\frac{H(0,\lambda)-H(0,0)}{\lambda}\,d\lambda .
\end{aligned}
$$

The numerators in the last two integrals are bounded by $C r^2$ and $C\lambda^{20}$. In the annulus $\mu\le r\le1$, set $\lambda=\mu/r$. Evenness and two bounded $r$ derivatives of $J$ give

$$
|H(r,\lambda)-H(r,0)-H(0,\lambda)+H(0,0)|
\le C r^2\lambda^{20},\qquad
\int_\mu^1 r^2(\mu/r)^{20}\frac{dr}{r}
=\frac{\mu^2-\mu^{20}}{18}.
$$

The omitted lower intervals in the last two finite-part integrals cost at most $C(\mu^2+\mu^{20})$, and $|I(\mu)-I(0)|\le C\mu^2$. Thus $|\alpha(\mu)-H(0,0)\log(1/\mu)-c_0|\le C\mu^2$.

**Exact continuum part of $c_0$.** In the scaled continuum integrand take $s=|u|^2$, $f(s)=s+(1+s)^{-9}$ and $g(s)=\log f(s)$. The scalar one-leg insertion is the divided difference $f[s,y]=(f(y)-f(s))/(y-s)$ at squared momenta $s,y$, extended by differentiation at coincidence. The vector bubble has four copies of the scalar bubble and a spin numerator $8C_A t^2$. The crossed terms vanish by the zero axis trace of the spin vertex. The vector tadpole has four scalar regulator copies, and its unregulated arch in these scaled variables is constant in $t$. Consequently the weighted angular integrand consists of half the scalar tadpole minus half the scalar bubble, together with the spin term $-4C_A/f(s)^2$. [Linear Wilson vertex and axis trace](OctoberDeterminantChannels.lean) · [Ordered divided differences](wilson_regulator_pole_reconstruction.md) · [Tadpole copies](OctoberBareVectorRegulator.lean)

Write $D(s,y)=f[s,y]^2/(f(s)f(y))$, and let the subscript $y$ denote differentiation at $y=s$. The scalar bubble before differentiation is $4C_A u_1^2 D(s,s+2u_0t+t^2)$. For the tadpole the two ordered factors use $f[s,s\pm2u_0t+t^2,s]$, whose first two derivatives in their middle argument at $s$ are $f'''(s)/6$ and $f''''(s)/12$. Using $\langle u_1^2\rangle=s/4$ and $\langle u_1^2u_0^2\rangle=s^2/24$, the determinant-weighted orbital part divided by $C_A$ is

$$
\frac{s f'''}{3f}+\frac{s^2 f''''}{18f}-sD_y-\frac{s^2}{3}D_{yy}.
$$

After multiplication by the radial measure factor $s$, this expression is exactly

$$
\frac{d}{ds}\left(
\frac{s^3g'''}{18}+\frac{s^2g''}{6}
-\frac{sg'}3+\frac{g}3+\frac{s^3(g')^3}{9}\right).
$$

The parentheses vanish at zero since $f(0)=1$. At infinity $g(s)-\log s$ and its first three scale-weighted derivatives tend to zero, since $g(s)-\log s=\log(1+s^{-1}(1+s)^{-9})$. Subtracting $\log(s)/3$ from the primitive thus gives the limit $1/9-1/6-1/3+1/9=-5/18$. The spherical radial measure is $s\,ds/(16\pi^2)$. Dilation by $u=\omega/\lambda$ identifies the last integral in $c_0$ with the integral of the scaled continuum kernel over $|u|>1$ after its massless pole is subtracted. Its sum with $I(0)$ is

$$
\frac{C_A}{16\pi^2}\left[-\frac5{18}
-4\left\{\int_0^1\frac{s\,ds}{f(s)^2}
+\int_1^\infty\left(\frac{s}{f(s)^2}-\frac1s\right)ds\right\}\right].
$$

The expression in braces can also be evaluated as a finite logarithmic sum. Put $P(s)=1+s(1+s)^9$, $N(s)=s(1+s)^{18}$ and let $\zeta$ range over the ten roots of $P$. They are simple since $P'(s)=(1+s)^8(1+10s)$ and neither critical point is a zero. No root lies on the nonnegative real axis. In the partial fractions of $N/P^2$, the double-pole coefficient at $\zeta$ is $N(\zeta)/P'(\zeta)^2$ and the simple-pole coefficient is $N'(\zeta)/P'(\zeta)^2-N(\zeta)P''(\zeta)/P'(\zeta)^3$. The latter coefficients sum to one by the behavior at infinity. Integration from zero to $T$ followed by subtraction of $\log T$ yields

$$
-\frac{612579511}{9612579511}
-\sum_{\substack{P(\zeta)=0\\\mathrm{polynomial\ roots}}}
\left(\frac{N'(\zeta)}{P'(\zeta)^2}
-\frac{N(\zeta)P''(\zeta)}{P'(\zeta)^3}\right)\log(-\zeta).
$$

The logarithms use the principal value and conjugate roots make the sum real. The rational term is the negative trace of multiplication by $N(s)/(sP'(s)^2)$ in $\mathbb Q[s]/(P)$. [Exact derivative and rational trace replay](check_wilson_finite_part.py)

**First possible higher logarithm.** For $1\le j\le9$, let $I_{2j}$ be the coefficient of $\mu^{2j}$ in $I(\mu)$, and $H_{2j}(0)$ the coefficient of $r^{2j}$ in $H(r,0)$. Write $J_{2j}(\lambda)$ for the coefficient of $r^{2j}$ in $J(r,\lambda)$, including $j=0,10$. Then

$$
c_{2j}=I_{2j}-\frac{H_{2j}(0)}{2j}
+\int_0^1\lambda^{19-2j}J_{2j}(\lambda)\,d\lambda
\qquad(1\le j\le9).
$$

Indeed $\int_\mu^1(\mu/r)^{20}r^{2j}J_{2j}(\mu/r)\,dr/r
=\mu^{2j}\int_\mu^1\lambda^{19-2j}J_{2j}(\lambda)\,d\lambda$. For $j<10$ extending the lower endpoint to zero costs at most $C\mu^{20}$ after the prefactor. The $j=10$ term equals $\mu^{20}J_{20}(0)\log(1/\mu)$ up to an error bounded by $C\mu^{20}$ since $J_{20}$ is smooth. Taylor expansion of $J$ through degree 20 leaves an even remainder bounded by $C r^{22}$ whose integrated contribution is at most $C\mu^{20}/2$. Therefore

$$
\left|\alpha(\mu)-H(0,0)\log(1/\mu)-c_0
-\sum_{\substack{j=1,\ldots,9\\\mathrm{even\ Taylor\ orders}}}c_{2j}\mu^{2j}
-J_{20}(0)\mu^{20}\log(1/\mu)\right|\le C\mu^{20}.
$$

**Sampled modes.** For $h\le\mu$, put $s^2=\mathrm{stone}(k)+\mu^2$. Shifts of internal momentum by one grid-cell radius $h$ and external momentum by at most $2h$ change $s$ by at most $3h$. Both shifted and original lengths are at least $\mu$, so each ratio lies between $1/4$ and $4$. Taking the fixed value of $s$ as a local unit in all variables, the derivatives through order four of each scaled inverse, one-leg and two-leg factor are bounded. In detail, $\mathrm{stone}(k+sw)/s^2$ has bounded nonconstant $w$ derivatives there since $|\sin(k_i+sw_i)|\le\sqrt{\mathrm{stone}(k+sw)}\le4s$, and the fixed one-leg factors vanish at zero and have bounded derivatives on the compact range of centered real representatives. The source's exact ordered regulator factors are smooth functions of the ratios on this compact domain. Two external and two internal derivatives, or four external derivatives, of each trace are consequently bounded by $Cs^{-6}$.

The centers with $|k|<\mu$ number at most $(3\mu/h)^4$ and have $s\ge\mu$. A shell $R\le|k|<2R$, $R=2^j\mu$, has at most $(5R/h)^4$ centers and $s\ge2R/\pi$. Hence

$$
h^4\sum_{\substack{k\\\mathrm{grid}}}s^{-6}
\le \left(81+\tfrac{2500}{3}(\pi/2)^6\right)\mu^{-2}.
$$

The centered periodic-cell integral kills its linear spatial Taylor term and costs at most $Ch^2s^{-6}$ per unit cell volume. The two sampled positive external nodes equal the corresponding negative nodes by the original wave-exchange identity. Evenizing the grid average preserves its second derivative at zero and its three sampled values, so the external second difference costs at most $7h^2/12$ times the averaged fourth-derivative bound. Together these give $|M_{n,\mu}-\alpha(\mu)|\le C h^2/\mu^2$. [Wave exchange](OctoberWilsonGridParity.lean) · [External stencil](OctoberEvenDifference.lean) · [Real scaled factors](measured_fourier_crossover.md)

**Funded side.** On the selected run take $L=S.\mathrm{block}(s)$, $\mu=L^{-1}$, and the actual finest side $n=S.\mathrm{period}(k)\,S.\mathrm{denominator}(s)\,L$. Since $S.\mathrm{denominator}(s)=e^{S.\mathrm{scale}(s)}$, the period-dependent error is bounded by

$$
C\frac{4\pi^2 e^{-2S.\mathrm{scale}(s)}}{S.\mathrm{period}(k)^2}.
$$

Here $L\to\infty$, the denominator diverges, every period is at least four, and $\log L/S.\mathrm{scale}(s)\to0$. The displayed error is eventually smaller than any fixed inverse power of $L$, uniformly in the physical period. Thus the finite-part formula and all displayed higher coefficients carry over to the actual circuit. For example, uniformly in $k$,

$$
\left|\frac{M_{n,L^{-1}}}{\log L}
+G.\mathrm{slopeConstant}-\frac{c_0}{\log L}\right|
\le\frac{C}{\log L}
\left(L^{-2}+\frac{4\pi^2e^{-2S.\mathrm{scale}(s)}}{S.\mathrm{period}(k)^2}\right)
$$

for all sufficiently large $s$. [Selected run and regulator](OctoberFundedPhysicalSlope.lean#L12-L20) · [Funded scale and period](OctoberFundedQuadratic.lean#L12-L24)

**A single momentum octave.** From the same smooth functions there are positive $A,B$ such that $|H(r,\mu/r)-H(0,0)|\le A r^2+B(\mu/r)^{20}$ on $\mu\le r\le1$. Integrating over $r\le |k|\le2r\le1$ bounds the unnormalized logarithmic remainder by

$$
\frac{3A}{2}r^2+\frac{(1-2^{-20})B}{20}(\mu/r)^{20}.
$$

For sufficiently small $\mu$ its minimum occurs inside the admitted interval at

$$
r=\left(\frac{(1-2^{-20})B}{3A}\right)^{1/22}\mu^{10/11}.
$$

The absolute error in the octave coefficient is at most $33A r^2/(20\log 2)$. The even radial average is essential for this squared lattice term. [Earlier pointwise octave bound](wilson_shell_variation.md)
