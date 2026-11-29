# Independent review of full-cap confinement and uniqueness

For $3\mid N$, $N\ge9$, each ordered compact root for $(1-u)\chi^E+u\chi^B$, $0\le u\le1$, satisfies $-2^{60}<N^4m<0$. For every sufficiently large fixed $N$ there is a single positive coupling interval on which every such probe has exactly one admissible root on the entire bare mass cap. The SHA-256 digests of the [proof](global_probe_uniqueness.md) and its [exact checker](check_global_probe_uniqueness.py) are `9c87f3db05da499de36ff90b42e038be3ad953f9ba2c8996010cef9bbccc39b4` and `2dc50283f4f239fb830a89ce66a58ff9b543a27078a3e21744659fb7ac43ce2d`.

At $-1/2592\le m<0$, $2m(1+w)+m^2<0$. Equations (4), (9), and (32) thus give $(b-\cosh\omega_f)_+\le w^2/b<2w^2$ at each nonzero spatial momentum, where the subscript $+$ means the positive part. In (15) the ratio $\sinh\omega_b/\sinh\omega_f<6$ absorbs the inverse fermion factor from $a$. The coefficient of $N^{-3}w^2\sinh\omega_b\exp[-t(\omega_b+F_0)]$ is at most $12384$, with $t=N/3$ and $F_0=|\log(1+m)|$. The bound $\omega_f\ge F_0$ holds throughout this mass interval by subtracting $m^2/[2(1+m)]$ from $\cosh\omega_f-1$. [Reference dispersion and differences](../../b08_physical/determinant/all_period_reference_determinant.md)

For a shell of maximum centered label $l$, use $N\sinh\omega_b<24l$, $N^2w<60l^2$, multiplicity $\le26l^2$, and $e^{-t\omega_b}<(3/5)^l$. Direct differentiation gives the shell sum

$$
\left.\left(q\frac{d}{dq}\right)^7\frac{q}{1-q}\right|_{q=3/5}
=\frac{17392785}{16},\qquad
12384\cdot24\cdot60^2\cdot26\cdot\frac{17392785}{16}
=30241071821376000<2^{59}.
$$

This bounds the positive parts of both scalar sums in units of $N^{-8}e^{-tF_0}$. In the same units the magnetic harmonic term is strictly less than $-3N^4|m|$, and the electric one is twice as negative. At $-N^4m\ge2^{60}$ both signs therefore hold strictly, including the window boundary.

I reconstructed the numerator from the twelve primitive traces with the time difference $-D$ and ran the symbolic checker. In the displayed quadratic numerator the two squared coefficients multiply $\sum pBrDy>0$, and each cross contribution has a positive difference factor from the axial mode. With $(1-u)^2+u^2\ge1/2$, the magnitude of the numerator on either sign region is at least

$$
\frac12\left(\sum pBrDy\right)
\min\!\left(\left|\sum pEaDz\right|,\left|\sum pBaDz\right|\right).
$$

At $m\ge0$ the axial mode makes both scalar sums strictly positive, including at $m=0$. This proves the exclusion also at $u=0,1$. At fixed $N$ continuity on each nonempty closed exterior mass interval makes this floor positive throughout its product with the closed probe interval. Uniform convergence of the six $g^{-2}$-scaled rows transfers both signs of the $g^{-4}$-scaled numerator. Zeros of the determinant in an exterior interval, if any, cannot give an admissible numerator zero. [Primitive traces](split_probe_roots.md) · [Fixed-period compact convergence](../../b08_physical/determinant/sources/compact_ward_root.md)

On $[-M,0]\times[0,1]$ in $(\zeta,u)$, $\zeta=N^4m$ and fixed $M>2^{60}+\beta_B$, the leading denominator is $-c_2\tau_1>0$ in the canonical scaling. Its two factors have uniform strict signs by the limiting primitive traces. Affine dependence of each row gives uniform convergence with one $\zeta$ derivative. For the quotient,

$$
\partial_\zeta\!\left[N^4\mathfrak m_N(\zeta/N^4,g)\right]
=\partial_m\mathfrak m_N(\zeta/N^4,g)
\longrightarrow 1
$$

in the ordered limits, uniformly up to both mass and probe endpoints. The intercept in (1) of the [mixed-probe calculation](probe_root_dependence.md) lies between $\beta_E>0$ and $\beta_B<M$. Hence the limiting quotient after scaling has opposite strict signs at $-M$ and $0$ for all $u$. Each probe has one simple zero in the inner interval. The strict outer signs confine that zero to $(-2^{60}/N^4,0)$ and exclude further zeros on the cap. Compactness gives one $g_*(N)>0$ for all probes at that period. The size of $g_*(N)$ relative to $g_N^2=K_0/\log N$ remains open.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 29, 2026.
