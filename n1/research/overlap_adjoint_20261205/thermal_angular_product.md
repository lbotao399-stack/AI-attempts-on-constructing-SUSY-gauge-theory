# Thermal angular determinant product on the unit four-torus

I checked equation (1) in `thermal_flat_continuum_coefficient.md`, Git blob `03752a0252b3e8d583a590fb02bede7415f40616`, against the following reduction. The physical period and Majorana normalization are those of that equation.

For spatial angle $a=\pi u$ and temporal angle $t=\pi w$ take $u\in[0,1]^3$, $w\in[0,1]$. For spatial momentum $n\in\mathbb Z^3$ set $p_n=|2\pi n+a|$. At regular angles write
$$
P(u,w)=\prod_{n\in\mathbb Z^3}\frac{\cosh p_n+\cos t}{\cosh p_n-\cos t},\qquad P'=\prod_{0\ne n\in\mathbb Z^3}\frac{\cosh(2\pi |n|)+1}{\cosh(2\pi |n|)-1}.
$$
The first product is the determinant on shifting the temporal twist by $\pi$ divided by the original determinant. In their heat-trace difference the zero time winding cancels by Poisson summation. Integrating each nonzero time winding $k$ with the $ds/s$ factor uses
$$
\frac1{\sqrt{4\pi}}\int_0^\infty s^{-3/2}e^{-p^2s-k^2/(4s)}ds=\frac{e^{-|k|p}}{|k|}.
$$
The minus sign in the logarithmic determinant leaves $4\sum_{k>0,\ k\,\mathrm{odd}} e^{-kp}\cos(kt)/k$. Its exponential is the indicated quotient. For $u\ne0$ the sum over nonzero winding and over spatial momentum converges absolutely. Continuity gives the remaining regular angles. As $(a,t)\to0$, the factor of spatial momentum zero is $4/(|a|^2+t^2)$ times a continuous function tending to one. Removing the single eigenvalue $|a|^2+t^2$ from the scalar Laplacian leaves a determinant continuous at zero twist. This follows directly from the heat trace with that eigenvalue removed, subtracting its untwisted counterpart: near zero heat time the continuum trace difference is exponentially small, and the two removed heat factors differ by $O(s)$ uniformly. At large heat time the positive remainder has a common spectral gap. Consequently $\det'_\zeta(-\Delta_0)/\det_\zeta(-\Delta_\tau)=1/(4P')$, and the normalized density in (1) is $[P(u,w)/(4P')]^2$.

There are sixteen periodic fundamental cells in $[0,4\pi)^4$ and sixteen independent sign reflections of the angles in each cell. The Jacobian in the folded cube is $\pi^4$ and the rescaled inverse square contributes $\pi^{-2}$. Together with $4096/(16\pi^2)$ these give $65536$. The remaining scalar factor in the integrand is $[1/(|u|^2+(1-w)^2)-1]_+$, with $[x]_+=\max(x,0)$.

For a cubic momentum cutoff $\|n\|_\infty\le K$, let $h=K+1$, $q=e^{-2\pi}$. The shell $\|n\|_\infty=m$ has $24m^2+2$ sites, and $p_n\ge\pi(2m-1)$. Since $|\log[(\cosh p+c)/(\cosh p-c)]|\le 4e^{-p}/(1-e^{-2p})$ for $|c|\le1$, the logarithmic error in $P/(4P')$ is at most
$$
4q^h\left(\frac{e^\pi}{1-e^{2\pi}q^{2h}}+\frac1{1-q^{2h}}\right)
\left(\frac{24h^2+2}{1-q}+\frac{48h q}{(1-q)^2}+\frac{24q(1+q)}{(1-q)^3}\right).
$$
Twice this bound controls the logarithmic error of the squared ratio. The estimate also multiplies any nonnegative angular integral by the corresponding two-sided exponential factors.

For the lower half set $u=s y_{1:3}$, $w=s y_4/2$. For the upper half set $w=1-s y_4/2$. In each of four charts one of the $y_i$ is fixed at one, $0\le s\le1$, the other three coordinates belonging to $[0,1]$. The Jacobian is $s^3/2$, and $E=|y_{1:3}|^2+y_4^2/4\ge1/4$. In the lower half the centered inverse factor is $s[y_4-sE]_+/(1-sy_4+s^2E)$. The normalized unsquared ratio times $s^2$ tends uniformly to $1/(\pi^2 E)$, so the complete transformed integrand without $65536$ tends to $y_4/(2\pi^4E^2)$. In the upper half the centered inverse factor is $[1/(s^2E)-1]_+$; the ratio divided by $s^2$ tends uniformly to $\pi^2 E/(16(P')^2)$. The transformed integrand divided by $s^5$ therefore tends to $\pi^4 E/(512(P')^4)$. These endpoint limits use the untruncated product; for cubic truncations replace $P'$ by its matching truncation.

Signed by OpenAI Codex, independent transfer reviewer. This verifies the analytic reduction, the removable radial limits and the product truncation bound. Errors from cubature require a separate bound.
