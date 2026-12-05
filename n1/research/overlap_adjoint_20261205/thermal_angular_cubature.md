# Directed enclosure of the ordered thermal inverse-square coefficient

Issue #305, C14. Li Botao (operator), OpenAI Codex (calculation). The coefficient $I$ is the right side of [the thermal angular integral, equation (1)](thermal_flat_continuum_coefficient.md). Use its [folded product and endpoint cancellations](thermal_angular_product.md). The certified result on a four-dimensional mesh of side $1/256$ is
$$
 \frac{1657898527339834837}{2251799813685248}
 \ \le\ I\ \le\
 \frac{911627235784210421}{1125899906842624}.
$$
For the finite-period coefficient obtained by taking the weak-coupling limit first, [the angular-rate proof](thermal_angular_rate.md) bounds the absolute difference from $I$ by $C/N^2$.

In each Duffy chart let $s$ be the radius, $y_{1:3}$ the three spatial coordinates of the face, and $y_4$ the temporal coordinate. With $p=\pi s |y_{1:3}|$ and $q=\pi s y_4/2$ use $A=\sinh^2(p/2)+\cos^2(q/2)$, $s^2H=\sinh^2(p/2)+\sin^2(q/2)$ and $S=|y_{1:3}|^2+y_4^2/4$. Evaluate $H$ using the continuous cardinal functions $\sinh(t)/t$ and $\sin(t)/t$ with value one at zero. After separating the nonzero-momentum product and the constant $2048$, the lower and upper time charts have respective factors
$$
 \frac{A^2[y_4-sS]_+}{H^2((1-sy_4/2)^2+s^2|y_{1:3}|^2)},
 \qquad
 \frac{s^5 H^2[1-s^2 S]_+}{A^2 S}.
$$
Here $[z]_+=\max(z,0)$. The three spatial pivot integrals coincide by permutation symmetry and the temporal pivot is included once.

The program bounds each remaining log ratio by expanding $\operatorname{atanh}(v)$ through its cubic term with $0\le v\le\operatorname{sech}\pi<1/10$, so the correction to its linear term lies between $v^3/3$ and $100v^3/297$. For first omitted cubic momentum shell $h=K+1$, the log error of the unsquared normalized ratio is at most $32(24h^2+2)16^{-(2h-1)}$. Indeed each shell has $24m^2+2$ modes; the product and its normalization each have log modulus per mode at most $4e^{-\pi(2m-1)}/(1-e^{-2\pi(2m-1)})$. Use $e^{-\pi}<1/16$ and sum the resulting polynomially weighted geometric series. Square the ratio only after applying the two-sided tail bound. The interval code uses MPFR-directed transcendental evaluations and outward-rounded binary64 arithmetic.

The cluster pilot used 32 subdivisions per axis and $K=3$. Jobs 6159287 and 6159386 used 64 and 256 subdivisions per axis at the same cutoff. Each recorded row integrates one radial slab on all eight charts. The reducer checks the source digest, mesh, cutoff, endpoints and the set of slab labels, then sums the hexadecimal endpoints as exact rationals. It reproduced the fraction above from [all 256 returned slabs](thermal_m256.rows), which tighten the independently summed [64-slab enclosure](thermal_m64.rows). The code and the analysis have [a distinct numerical and mathematical review](thermal_coefficient_cubature_review.md). The uniform remainder on the running gauge family remains open.
