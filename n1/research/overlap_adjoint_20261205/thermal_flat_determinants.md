# Uniform bounds on the first correction at physical resolution

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. Consider the coefficient in equation (1) of [the thermal inverse-moment calculation](thermal_inverse_moment.md), at $N=32b$, $b=3^j$, $j\ge1$. There are constants $0<c<C<\infty$ independent of $j$ between which this coefficient lies.

## A uniform estimate for the twisted scalar determinant

Use $L(k)=2\sum_{\mu\ {\rm axes}}(1-\cos k_\mu)$ for the periodic scalar Laplacian symbol, $k$ a grid point in $(2\pi/N)\mathbb Z^4$ modulo $2\pi$ in each component. In this note $A(k)$ denotes the free overlap singular value squared. Both are those of the [source symbol](free_anchor.md). For a twist $u$ reduce each component modulo $2\pi$ into $[-\pi,\pi]$ and use its Euclidean norm $|u|$. Products over $k$ count grid momenta once. Uniformly for all twists,
$$
 c |u|^2 \ \le\
 N^2\frac{\prod_k L(k+u/N)}{\prod_{k\ne0}L(k)}
 \ \le\ C |u|^2.                                                     \tag{1}
$$

To prove this, smooth $\log(N^2 L(k))$ to zero inside $|k|\le 8/N$ by multiplying by a smooth radial cutoff which equals one for $|k|\ge16/N$. Use the principal cube around zero, extended periodically. Denote the resulting function by $f_N$. In the transition annulus $\log(N^2L)$ is bounded and each derivative of order $m\ge1$ costs at most $C_m N^m$. Outside, its derivatives of order $m$ are bounded by $C_m|k|^{-m}$ near zero because $L$ has a quadratic zero and smooth Taylor series, and are bounded away from zero momentum. Thus
$$
 \|\partial_\mu^5 f_N\|_{L^1}\le
 C\left(N^5N^{-4}+1+\int_{16/N}^{1}r^{-2}\,dr\right)\le C'N .
$$
For a periodic function with these integrable fifth derivatives, integrate its Fourier coefficient by parts in the axis of largest frequency. Its absolute value at a nonzero integer frequency $n$ is at most $C|n|^{-5}\max_\mu\|\partial_\mu^5 f_N\|_1$. This gives an absolutely convergent Fourier series. Summing over the shifted and unshifted fine grids, the zero Fourier coefficient cancels and only frequencies $Nm$, $m\in\mathbb Z^4$, survive:
$$
 \left|\sum_{k\ {\rm grid}}[f_N(k+u/N)-f_N(k)]\right|
 \le C N^{-1}\max_\mu\|\partial_\mu^5 f_N\|_1
             \sum_{\substack{0\ne m\in\mathbb Z^4\\{\rm Fourier\ modes}}}|m|^{-5}\le C'.
$$
Restoring the true logarithms for $k\ne0$ incurs bounded total error. Only boundedly many grid points have distance at most $16/N$ from zero before or after the shift; each such nonzero label has shifted distance at least $\pi/N$. The omitted $k=0$ term is therefore the sole factor left outside a bounded exponential. For $u\ne0$, $4|u|^2/\pi^2\le N^2 L(u/N)\le |u|^2$ by the sine bounds. At $u=0$ both sides of (1) vanish.

## The overlap correction to the scalar determinant

With $B=L/2$ and $R^2=1+2\sum_{\mu<\nu\ {\rm axis\ pairs}}(1-\cos k_\mu)(1-\cos k_\nu)$, the exact donor expression is
$$
 \frac{4A(k)}{L(k)}=\frac{1+(R-1)/B}{R}.
$$
This extends positively and continuously through zero with value one. Write $\ell=\log(4A/L)$ with that value assigned to the ratio. For $0<|k|\le1$, differentiating $(R-1)=(R^2-1)/(R+1)$ gives derivatives of order $m\le5$ bounded by $C_m|k|^{4-m}$. Derivatives of $1/B$ cost at most $C_m|k|^{-2-m}$. Leibniz and the smooth logarithm consequently give $|\partial^m\ell(k)|\le C_m|k|^{2-m}$ for $0\le m\le5$. These are also weak derivatives through the origin: at the fifth integration by parts the boundary of radius $\epsilon$ costs at most $C\epsilon^{3}\epsilon^{-2}$, and the lower orders cost less. The fifth derivatives are integrable in four dimensions. The same Fourier argument gives, for any two twists $u,v$,
$$
 \left|\sum_{k\ {\rm grid}}\big[\ell(k+u/N)-\ell(k+v/N)\big]\right|
 \le C/N.                                                            \tag{2}
$$
At a twist producing a zero, retain the scalar zero factor explicitly. No inverse or logarithm of a zero determinant is used.

## Application to the gauge integral

Write $\tau=(0,0,0,\pi)$ for the thermal seam, and $d(u)$ for the distance of $u$ to $2\pi\mathbb Z^4$. In the following products the unshifted momenta are periodic. At the commuting representative $U_\alpha$, each charged color has spin multiplicity four and contributes a factor $A$ for each fine momentum to the Pfaffian. Indeed the Pfaffian is the product of the square roots of all singular values, and $\prod_{\rm four\ spin\ modes}(\sqrt A)^{1/2}=A$. Neutral color cancels in $p(U_\alpha)/p_*$. Inversion of the momentum grid, evenness of the symbol and $2\tau=0$ modulo $2\pi$ give identical determinants for both charged colors. The Gaussian density $h_N$ is the one in [equations (2)–(3) of the compact gauge integral](../wilson_thermal_mass_root/README.md). Therefore its normalized product with $p$ is exactly
$$
 \frac{h_N(\alpha)p(U_\alpha)}{V p_* \prod_{k\ne0} L(k)^{-3}}
 =\frac1{N^4}
 \left[\frac{\prod_{k\ne0} L(k)}{\prod_k L(k+\alpha/N)}\right]^2
 \left[\frac{\prod_k A(k+(\alpha+\tau)/N)}
            {\prod_k A(k+\tau/N)}\right]^2 .                         \tag{3}
$$
Formula (1) bounds the first squared ratio divided by $N^4$ above and below by fixed multiples of $d(\alpha)^{-4}$. For the second ratio, take the quotient of (1) at $\alpha+\tau$ and at $\tau$, and then apply (2). As $d(\tau)=\pi$, the right side of (3) lies between fixed positive multiples of $d(\alpha+\tau)^4/d(\alpha)^4$ wherever $d(\alpha)>0$. This describes the loss at a center and the gain at the thermal resonance in the same measure.

The positive continuous ratio $4A/L$ has a positive minimum and finite maximum on the momentum torus. The least shifted grid distance is $d(u)/N$, so $Ns(U_\alpha)$ is bounded above and below by fixed multiples of $\min(\pi,d(\alpha+\tau))$. Near a center more is needed. The free $4$-spin matrix $D(k)$ is smooth periodic with bounded first derivatives since $R\ge1$. Varying all symbols by the reduced angular shift divided by $N$ changes their least singular value by at most $C d(\alpha)/N$. This comparison is at fixed spin and color after relabeling each charged grid. Near a center $Ns_*$ and $Ns(U_\alpha)$ are bounded away from zero, and hence
$$
 b^{-2}|s(U_\alpha)^{-2}-s_*^{-2}|\le C\,d(\alpha).
$$
Consequently the integrand of the inverse-moment coefficient, including (3), is bounded by $C d(\alpha)^{-3}$ near a center and by $C d(\alpha+\tau)^2$ near a resonance. Both are integrable in four angular dimensions. Elsewhere it is uniformly bounded. For a lower bound take a fixed small annulus $0<\rho\le d(\alpha+\tau)\le2\rho$ about any resonance. There $Ns(U_\alpha)\le 2C\rho$ while $Ns_*\ge1$. Choosing $2C\rho<1/2$ gives a strictly positive period-independent lower bound for the rescaled inverse difference. Equation (3) also has a strictly positive lower bound on this annulus. Integrating proves the two-sided claim, including the original $1/(16\pi^2)$ in (1) of the inverse-moment note.

This bounds a coefficient obtained by first taking $g\downarrow0$. The remainder on the interacting $g_N^2=K_0/\log N$ sequence remains to be bounded.

Signed by OpenAI Codex.
