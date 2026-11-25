# The finite Wilson determinant with a continuously variable regulator

Fix a simple October gauge group. On a finite four-torus of side $n\ge4$, use a top path whose action at the identity agrees with the Wilson energy through the fourth derivative. For regulator $0<\mu\le1$ let $P$ be its regulated stationary determinant in the source's link chart. Write $\mathrm{transverseMode}(P,i,j)$ for its two-wave Taylor coefficient per site at the pair of opposite momenta $\pm 2\pi j/n$, with source color $i$ and transverse polarization. With $h=2\pi/n$, the measured curvature is

$$
\operatorname{Re}\frac{\mathrm{transverseMode}(P,i,2)-
2\mathrm{transverseMode}(P,i,1)+\mathrm{transverseMode}(P,i,0)}{h^2}.
$$

For the original bare Wilson vertices the additional interaction vertices can be set to zero in the published comparison. The vector and ghost symbols still obey the ellipticity estimate at every real $\mu$ in the indicated interval. Their integrated two-wave kernel obeys the absolute logarithmic bound, and its finite grid differs from that integral by at most $D/(n^2\mu^8)$. Thus for constants $B\ge0$ and $D>0$ depending only on the group,

$$
\left|\operatorname{Re}\frac{\mathrm{transverseMode}(P,i,2)-
2\mathrm{transverseMode}(P,i,1)+\mathrm{transverseMode}(P,i,0)}{h^2}
+G.\mathrm{slopeConstant}\log(1/\mu)\right|
\le B+\frac{D}{n^2\mu^8}.
$$

If $\mu\downarrow0$ and $n^2\mu^8\log(1/\mu)\to\infty$, division by $\log(1/\mu)$ makes both error terms vanish. The finite measured curvature divided by $\log(1/\mu)$ therefore tends to $-G.\mathrm{slopeConstant}$ for every such sequence of paths and colors. At $\mu=n^{-1/4}$ the bounds become $B+D$ and $4(B+D)/\log n$, respectively. [Joint limit](OctoberDiagonalRegulator.lean)

[Continuous-regulator comparison](OctoberContinuousRegulator.lean) · [Measured finite-grid bound](OctoberRegulatedGrid.lean)
