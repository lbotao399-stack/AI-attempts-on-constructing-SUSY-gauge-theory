# Independent review of the all-period Ward endpoint margins

For every prescribed $3\mid N$, $N\ge39$, the original full-probe ordered compact quotient satisfies $\mathfrak m_{N,0}(-1/2592)<-2^{-48}$ and $\mathfrak m_{N,0}(1/2592)>2^{-48}$. The SHA-256 digests of the [proof](all_period_negative_endpoint.md) and [checker](check_all_period_negative_endpoint.py) are `624ffc1df1e3a49e2c15308ceea07fa0e4309915910d4252eb2dbdc5da1a853a` and `a5992e7d393e6d1cf0983a94877c453faf6dbda3ceb3cbf02f05da2189b74397`.

At $m=-\varepsilon$, $\varepsilon=1/2592$, the compact harmonic term in the magnetic scalar sum is $6(b-b^{-1})U/N^4$, $b=1-\varepsilon$, and the electric term is twice this value. Both are below $-2^{-10}b^t/N^4$ at $t=N/3$. For a nonzero mode with positive fermion scalar coefficient, $2w^2>2\varepsilon(1+w)-\varepsilon^2$ and $2/52^2<2\varepsilon-\varepsilon^2$, so $w>1/52$. Then both energies exceed $19/100$. In (15) the two image products each cost at most $4e^{-t(\omega_b+\omega_f)}$. Including the electric strength gives prefactor at most $252/N^3$, and the image coefficients together cost at most $336$. Since $252\cdot336<2^{17}$, the ratio of the positive part of the entire grid to the magnetic zero-mode floor is below $2^{27}N^4e^{-N/8}$. This decreases for $N\ge384$. At $384$ it is below $2^{27+36-64}=1/2$. [Original Fourier rows and centered differences](../../b08_physical/determinant/all_period_reference_determinant.md)

I reran the 104-bit Arb checker for all 114 periods from 42 through 381. The omitted positive part costs at most $2^{17}e^{-55}<2^{-56}$ because a shell of maximum centered label $l$ obeys $N\omega_b\ge2l$ and $N\omega_f\ge l$. As a separate 160-bit check I used the original $G_+(s)(b-\cosh\omega_f)H(s)$ at $s=t\pm1$, the literal centered difference, the first expression for $E$ in (7), and the separate zero mode in (13). I used all labels through $\min(56,\lfloor N/2\rfloor)$ and added $2^{17}e^{-57}$ only on incomplete grids. In the following table each entry is a strict upper bound after multiplication by $10^5N^4/(1-\varepsilon)^t$.

| $N$ | $\sum pEaDz$ | $\sum pBaDz$ |
|---:|---:|---:|
| 42 | $-368$ | $-150$ |
| 108 | $-926$ | $-690$ |
| 111 | $-928$ | $-692$ |
| 381 | $-968$ | $-725$ |

At each mass endpoint $F_0=|\log(1+m)|\ge1/2593$. Termwise in (15), $Dz\le\coth(NF_0/6)Dx<400Dx$ for $N\ge39$. Hence $0<\delta_{N,0}\le401c_{2,0}(-\tau_{1,0})$. For the second row the bounds $r^2\le4(w+2)\le32$, $N\sinh\omega_b<24l$, and shell size $\le26l^2$ give

$$
N^4 e^{tF_0}c_{2,0}
<72+2016\cdot24\cdot26\sum_{l=1}^{\infty}l^3(3/5)^l
=110859912<2^{27}.
$$

In (31) the coefficient of $\sum pBaDz$ is $-\tau_{1,0}>0$, and the coefficient of $\sum pEaDz$ is $\sum pB(Dx+rDy)>0$. The two negative sums give $-\mathfrak m_{N,0}>2^{-38}/401$ for $N\ge42$. The separately enclosed period 39 gives $10^6\mathfrak m_{39,0}(-\varepsilon)<-25$. At the positive endpoint all scalar contributions are nonnegative, and the magnetic harmonic term exceeds $2^{-12}e^{-tF_0}/N^4$, giving $\mathfrak m_{N,0}>2^{-39}/401>2^{-48}$. [Period 39 enclosure](finite_ward_endpoints_scope.md)

The full determinant is strictly positive on the mass cap for every $N\ge39$. The quotient is positive at $m=0$, so a root lies in $(-\varepsilon,0)$. The [period-six contact](period_six_contact.md) and [periods 9–36](finite_ward_endpoints_scope.md) exclude every earlier prescribed period. The [pure-probe determinants](probe_root_dependence.md) also give separate electric and magnetic roots for $N\ge42$. For each fixed $N$ the strict full endpoint margins persist under compact convergence of the six scaled rows. Existence at positive coupling consequently has the quantifier $\forall N\,\exists g_*(N)>0\,\forall g\in(0,g_*(N))$. Comparison at the prescribed $g_N^2=K_0/\log N$ remains open. [Fixed-period compact convergence](../../b08_physical/determinant/sources/compact_ward_root.md)

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 29, 2026.
