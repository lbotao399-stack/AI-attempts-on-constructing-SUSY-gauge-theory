# Independent review of the homogeneous mass obstruction

Issue #305, C14. Reviewed [the homogeneous mass obstruction](localized_pin_mass_obstruction.md), Git blob `c5aabb7d1083b77df0f11621225e2a92a34596bf`, SHA-256 `904b3ab3bfd8c725c78384b39f6dea9db6e88b15ec5eacc1484e0bf41ca9a06e`.

**Unstripped homogeneous mass.** In the original terminal matrix $L=D+tP$, $P$ is an orthogonal projection of fixed rank $r$, and normality and the overlap circle give $\operatorname{Re}D=D^*D$. For any positive additive scalar $u$, weighted Cauchy–Schwarz applied to the three vectors $Dv,Pv,v$ gives
$$
 \|(L+u)v\|^2\le(1+t+u)
    (\|Dv\|^2+t\|Pv\|^2+u\|v\|^2)
 =(1+t+u)\operatorname{Re}\langle v,(L+u)v\rangle .
$$
Putting $v=(L+u)^{-1}w$ yields $\operatorname{Re}(L+u)^{-1}\ge(1+t+u)^{-1}$. The derivative of the real logarithm of the positive terminal Pfaffian is half the trace of this Hermitian part. In dimension $n=12V$, integration gives the fieldwise estimate
$$
 T_{b,m1}\ge[(1+t+m)/(1+t)]^{6V}T_b.
$$
Here and below a possible zero of $T_b$ at $u=0$ is handled by integrating from a positive lower mass and taking its continuous limit. The original inequality $T_b\ge2^{-r/2}p_0$ consequently also lower-bounds the integrated homogeneous *excess* $T_{b,m1}-T_b$ in $Z_0$ units. [Terminal vacuum identity](terminal_spectral_probability.md)

**Removing the scalar contact.** Let $y$ be any squared singular value of $D$. Normality and the circle relation give $\operatorname{Re}z=|z|^2=y$ for the corresponding eigenvalue. Its inverse at additive mass $u$ satisfies
$$
 \operatorname{Re}(z+u)^{-1}-\frac1{1+u}
 =\frac{u(1-y)}{(1+u)[y(1+2u)+u^2]}\ge0 .
$$
At least $n/64$ modes lie in $1/256\le y\le255/256$ on every admitted field. For those modes the last difference is at least $u/[256(1+u)^3]$. The resolvent identity gives rank at most $r$ for $(L+u)^{-1}-(D+u)^{-1}$, and at most $2r$ for its Hermitian part. By intersecting a spectral subspace with the kernel of this Hermitian difference and using min–max, at most $2r$ eigenvalues of $\operatorname{Re}(L+u)^{-1}$ can fall below $(1+u)^{-1}$, and at least $n/64-2r$ remain above that level by the displayed hard-band margin. All the exceptional eigenvalues retain the universal lower bound $(1+t+u)^{-1}$ above. Subtracting the full scalar contact therefore gives, for large $N$,
$$
 \frac{d}{du}\log\frac{T_{b,u1}}{(1+u)^{6V}}
 \ge \frac{(n/64-2r)u}{512(1+u)^3}
        -\frac{rt}{(1+u)^2}.
$$
Using $\mu=m/(1+m)$ and integrating yields
$$
 \frac{T_{b,m1}}{(1+m)^{6V}}
 \ge T_b\exp\!\left[\frac{n/64-2r}{1024}\,\mu^2-rt\mu\right].
$$
Thus the contact-stripped homogeneous *excess*, with the original $T_b$ subtracted, has an integrated lower bound in $Z_0$ units given by $2^{-r/2}$ times the exponential minus one whenever the exponent is positive. This comparison improves the lower bound for the absolute stripped term, which already follows from
$$
 \frac{T_{b,m1}}{(1+m)^{6V}}
 =c_b^{r/2}\operatorname{Pf}\!\left[C\left(D_\mu+
         \frac{t}{1+m}P\right)\right]\ge c_b^{r/2}p_\mu .
$$
Indeed $D_\mu$ has strictly positive Hermitian part, and increasing the coefficient of $P$ has nonnegative logarithmic derivative by inverse accretivity. The hard-band vacuum inequality integrates $p_\mu$ to at least $Z_0\exp(3V\mu^2/256)$. [Hard-band eigenvalue count and original vacuum estimate](massive_vacuum_bulk.md)

**Dilution scale and scope.** With $p$ the independent mark occupation probability and $\lambda=e^{-\eta\sqrt\beta}$, the lower example on a radius-$\lceil|\log p|^{1/5}\rceil$ ball gives a nonzero physical coefficient requiring $m\ge\lambda e^{-C|\log p|^{1/5}}$ in any all-degree coefficientwise homogeneous majorant. The condition $|\log p|\le C'\beta$ on the stated trajectory implies $\log(1/\min(1,m))\le C''(1+\sqrt\beta)$. Since $\beta$ is bounded above by a fixed multiple of $\log N$, $V\mu^2\to\infty$ and the preceding excess diverges even in original vacuum units. The lower estimate on $m$ comes from the compulsory scale of a homogeneous *coefficientwise majorant*. It does not lower-bound the original integrated sparse pin density. For actual selected templates, the scalar contact alone has logarithm at most $\tfrac12\operatorname{Tr}(\lambda W_I)\le C\lambda|I|$ by $\log(1+x)\le x$ and summability of the fixed exponential tails. [Coefficientwise sharpness](localized_pin_dilution.md) · [Physical pin weights](localized_pin_comparison.md)

Keeping the actual hard-band count $h$ in the preceding min–max calculation gives exactly (1) with $h-2r$. I accept (1) and the divergence of the contact-subtracted homogeneous excess with the initial terminal density removed.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
