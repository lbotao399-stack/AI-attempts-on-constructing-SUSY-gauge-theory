# Invariant mass and the Euclidean momentum subtraction of the October trace

Take the centered stress trace in the selected $SU(2)$ phase of the pinned October construction. Its positive Lorentz-invariant spectral measure $\mu$ has the [ultraviolet cone limit](trace_spectrum_and_wick.md) with density $c[(p^0)^2-|\mathbf p|^2]^2$ on the forward cone, $c=3/(512\pi^5)$. Use the Källén–Lehmann invariant-mass-squared measure $\rho$ with shell integration $d^3\mathbf p/(2\sqrt{u+|\mathbf p|^2})$ at $p^0=\sqrt{u+|\mathbf p|^2}$ and mass squared $u$. This fixes its normalization in the original Lebesgue convention. Then
$$
 \lim_{M\to\infty}\frac{\log^2 M}{M^6}\,\rho([0,M^2])
       =\frac{1}{512\pi^5}.                                           \tag{1}
$$
In Euclidean momentum let $s=|k|^2$ in the original physical units. Subtract the scalar two-point function and its first $s$ derivative at a fixed $s_0>0$ inside the spectral integral. For the Fourier convention $\int e^{-ik\cdot x}K_2(x)\,d^4x$, the resulting twice-subtracted function $\Pi$ obeys
$$
        \lim_{s\to\infty}\frac{\log s}{s^2}\Pi(s)
          =\frac{3}{16\pi^2},\qquad
        \lim_{s\to\infty}(\log s)\Pi''(s)=\frac{3}{8\pi^2}.            \tag{2}
$$

**Reading the invariant mass from the cone.** On the future cone away from its vertex, disintegrating the positive Lorentz-invariant scalar measure along the invariant mass gives the stated shell measures. One can first restrict to bounded $u$ and strictly positive spatial annuli, where the shell masses are bounded above and below by finite positive constants. Lorentz invariance and uniqueness of invariant measure on each positive mass hyperboloid and on the punctured future light cone then give the scalar measure $\rho$. A separate finite atom of $\mu$ at the zero four-vector would be killed by the ultraviolet rescaling and would give only a distribution at zero momentum. The derivation below uses $s>0$.

Under $p\mapsto p/M$ the shell at mass squared $M^2u$ acquires a factor $M^2$. To test $M^{-6}\log^2 M\,\rho(M^2du)$ against a continuous compactly supported $f(u)$ on $[0,\infty)$, fix a smooth nonnegative nonzero spatial test $w(\mathbf p)$ supported in $1<|\mathbf p|<2$. Divide $w(\mathbf p)f(u)$ by its shell normalization
$$
                   \int\frac{w(\mathbf k)}{2\sqrt{u+|\mathbf k|^2}}\,d^3\mathbf k .
$$
This denominator is positive, continuous and bounded below on the compact mass window. On the forward cone the resulting test is continuous and compactly supported, including at $u=0$; it avoids the cone vertex. Apply the cone limit and use $du=2p^0 dp^0$ at fixed spatial momentum. The limiting integral is $c\int_0^\infty f(u)u^2\,du$. Thus the full rescaled invariant-mass measure converges vaguely, and the unit-mass-squared cap gives (1), since its endpoint has zero limiting measure.

**Subtractions and Fourier factors.** The scalar Euclidean shell for nonzero time has kernel $e^{-|t|\sqrt{u+|\mathbf p|^2}+i\mathbf p\cdot\mathbf x}$. Spatial Fourier integration contributes $(2\pi)^3$, while the temporal integral cancels the denominator $2\sqrt{u+|\mathbf p|^2}$ and gives $(s+u)^{-1}$. The spectral prescription is therefore
$$
 \Pi(s)=(2\pi)^3\int_0^\infty
         \frac{(s-s_0)^2}{(s+u)(s_0+u)^2}\,\rho(du),\qquad
 \Pi''(s)=2(2\pi)^3\int_0^\infty\frac{\rho(du)}{(s+u)^3}.            \tag{3}
$$
It sets $\Pi(s_0)=\Pi'(s_0)=0$ and fixes the quadratic polynomial ambiguity by (2). The convergent integral gives a component of one Euclidean contact prescription for the selected trace. The separated two-point theorem by itself allows other distributions supported at coincidence.

Put $A(U)=\rho([0,U])$. Equation (1) gives $A(U)\log^2 U/U^3\to4c/3$. Stieltjes integration by parts on $[s,\infty)$ gives
$$
   \int_{[s,\infty)}u^{-3}\rho(du)
      =-s^{-3}A(s^-)+3\int_s^\infty A(u)u^{-4}\,du .
$$
The boundary term is $O(1/\log^2 s)$; multiplying the integral term by $\log s$ gives $4c$ in the limit by comparison with $\int_s^\infty du/(u\log^2 u)$. For $u\ge s$ replacing $u^{-3}$ by $(s+u)^{-3}$ changes the integral by at most $3s\int_{[s,\infty)} u^{-4}\rho(du)=O(1/\log^2 s)$, by the same integration by parts and $A(u)\le C u^3/\log^2 u$. The contribution below $s$ is at most $s^{-3}A(s)$ of that same order. Consequently differentiation twice under the integral is justified on compact subintervals of $s>0$ and $(\log s)\Pi''(s)\to8(2\pi)^3 c$. Integrating twice from $s_0$, or applying l'Hôpital twice against $s^2/\log s$, gives the other equality in (2). One subtraction in the positive spectral integral would leave a fixed-sign tail of order $u^{-2}$ for $s\ne s_0$; (1) gives divergence already on the intervals $[U,2U]$. The inverse squared logarithm in the original trace law is needed for the two-subtraction convergence.
