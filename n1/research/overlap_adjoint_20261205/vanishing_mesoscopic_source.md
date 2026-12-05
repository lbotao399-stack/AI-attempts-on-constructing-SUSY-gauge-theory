# The logarithmic source correction on one running massless sequence

Issue #305, C14, adjoint overlap. Li Botao, operator. OpenAI Codex, calculation. Use exactly the massless vacuum $Z_0$, growing block side $L$, rank $r$, integrated centered polynomial $F_N$ and limiting singular value $s(p)$ of the [source pressure theorem](mesoscopic_source_pressure.md). In that theorem's units let the source strength in the coarse propagator be $\lambda=L^{-1/4}$. On this **single running sequence**, with $d^4p/(2\pi)^4$ the normalized momentum measure on the principal cube,
$$
 \left|\frac1r\log\frac{F_N(\lambda/L)}{Z_0}
  -\frac{\lambda^2}{4}\int s(p)^2\,\frac{d^4p}{(2\pi)^4}
  +\frac{\lambda^4}{4\pi^2}\log(1/\lambda)\right|
 \le C\lambda^4 .                                                      \tag{1}
$$
Thus the nonanalytic fourth-order coefficient survives the original gauge and Majorana integrals before the source is sent to zero. The expression is a difference of finite-strength pressures. A derivative of the finite-cutoff pressure at zero would require additional control.

### Uniform errors down to the chosen strength

Use $x_0=\beta^{-1/15}$ from the zero-endpoint proof and put $M=N/L$. Equations (2) and (3) there give the following errors when comparing $r^{-1}\log[F_N(\lambda/L)/Z_0]$ to the free coarse momentum mean of $\log(1+\lambda^2 k^2)/4$, where $k$ denotes the free scaled singular value. The base comparison costs $C(L^4\beta^{-1/40}+\beta^{-1/30})$. The shell rank and kernel costs are at most $CL^{-4}\log\beta$, and the shell norm cost is at most $C(\lambda+Lx_0)/L$. Omitting the free comparison at $x_0$ costs at most $C(Lx_0)^2$: indeed $k\le C/|p|$ and the dyadic sums of $|p|^{-2}$ on the shifted grid are uniformly bounded in four dimensions. Removing the complement of the shell costs at most $4e^{-2V}/r$. The fixed coupling assumptions imply $L^{256}\le\beta<(3L)^{256}$ and $\log M$ grows as $\beta$ within constant factors. In particular $x_0<\lambda/L$ eventually and the sum of these errors is bounded by $C/L$.

For clarity the free momentum mean can be replaced by its continuum integral at this precision. In the notation $q=p+2\pi n$ of the pressure proof, write $w_L(q)$ and $w(q)$ for the finite and limiting squared alias weights. On retained aliases,
$$
 0\le w_L(q)-w(q)\le Cw(q)|q|^2/L^2 .
$$
This follows by writing their ratio of factors as the product of $[(q_\mu/(2L))/\sin(q_\mu/(2L))]^2$ and using Taylor's inequality on the compact interval $[-\pi/2,\pi/2]$; at zeros the multiplicative identity extends by continuity. The fine scaled centered free multiplier at $q/L$ differs in norm from $-2i\gamma\cdot q/|q|^2$ by at most $C|q|/L^2$, by the expansion at zero and boundedness away from zero in the principal cube. The sum of either set of weights on retained aliases is at most one and $|q|\le2\pi L$ there. Omitted aliases have $|q|\ge\pi L$ and total limiting weight at most one. These bounds give an operator difference at most $C/L$ uniformly at nonzero $p$ and hence a difference at most $C\lambda/L$ for the logarithmic test.

For the limiting vector multiplier, the derivatives of the nonprincipal aliases on the principal cube sum absolutely and uniformly. Each differentiated squared sine quotient or undifferentiated one in axis $\mu$ is bounded by $C/(1+|n_\mu|)^2$; the nonprincipal vector factor and its derivatives are bounded. The principal alias has derivative norm bounded by $C/|p|^2$. Away from the pole the norm $s(p)$ therefore has local Lipschitz bound $C(1+|p|^{-2})$, including its zeros. Periodicity follows by relabeling aliases. Grid cells within distance $4\pi/M$ of the origin cost at most $C M^{-4}(1+\log M)$ in both log means by direct radial integration and the thermal shift. On each remaining cell compare to its center with Lipschitz cost $C\lambda M^{-1}(1+|p|^{-2})$. The normalized sum of this bound is $C\lambda/M$. The total free replacement error is at most $C/L$. It remains to expand the continuum integral with an error of this size, which equals $\lambda^4$.

### The coefficient at the origin

Every singular value of the limiting multiplier differs from $2/|p|$ by at most $C$ on the principal cube, by the principal-alias expansion and the bounded remainder. The normalized measure of $\{p:s(p)>t\}$ therefore differs from $1/(2\pi^2t^4)$ by at most $Ct^{-5}$ for all sufficiently large $t$, using the four-ball volume. Write $T=1/\lambda$ and use this estimate in the layer-cake integrals. With all momentum integrals in the same normalized measure,
$$
 \left|\int_{s\le T}s^4-\frac{2}{\pi^2}\log T\right|\le C,
 \qquad\int_{s\le T}s^6\le C T^2,
 \qquad\int_{s>T}s^2\le C T^{-2}.
$$
The truncation of the fourth power at $T$ adds only the boundary term $T^4\operatorname{vol}\{s>T\}\le C$. On $s\le T$, the error of $\log(1+\lambda^2s^2)-\lambda^2s^2+\lambda^4s^4/2$ is bounded by $\lambda^6s^6/3$. On $s>T$, $0\le\lambda^2s^2-\log(1+\lambda^2s^2)\le\lambda^2s^2$. Integrating and restoring the Majorana factor $1/4$ proves (1).

Signed by OpenAI Codex.
