# The signed vacuum cost of moving the mass by an amount of order the squared coupling

For the original thermal Wilson–Majorana partition $Z_m$ at $g^2=K/\log N$, $K>0$, choose real bare masses $m_1,m_2\to0$. Whenever $m_2\ne m_1$,
$$
 \lim_{N\to\infty}\frac{\log Z_{m_2}-\log Z_{m_1}}{N^4(m_2-m_1)}
 =6\int_{[-\pi,\pi]^4}\frac{W(p)}{W(p)^2+\sum_{\mu\;\mathrm{coordinate\ axes}}\sin^2 p_\mu}
                         \frac{d^4p}{(2\pi)^4},\qquad
 W(p)=\sum_{\mu\;\mathrm{coordinate\ axes}}(1-\cos p_\mu).
$$
This gives the signed intensive log partition difference divided by $g^2$ by multiplying the displayed right-hand side by $\lim[(m_2-m_1)/g^2]$, when that limit exists. In particular the mass-dependent part of the flat-subtracted intensive pressure difference between $m_1=0$ and $m_2=-b g^2$ is $o(g^2)$ for each fixed real $b$.

The physical partition is positive in the transfer interval even when individual gauge Pfaffians have either sign. At finite volume differentiate its Grassmann polynomial before any conditional division. Varying the diagonal Dirac mass produces one original local scalar bilinear per site, with the Majorana factor $1/2$. Thus $N^{-4}\partial_m\log Z_m$ is its normalized, translation-averaged one-point cofactor. For positive invertible fibers this equals one half the spin-color trace of the site-diagonal Dirac inverse after gauge averaging. The cofactor expression is the defining expression at all other masses. Temperature signs leave the coincident bilinear invariant under moving the time seam. The [complete original equal-time comparison](signed_slice_gluino_hierarchy.md), including its coincident contraction, applies to each sequence $m_N\to0$. It gives the flat massless one-point functional. In the flat symbol, the spin trace of the vector part is zero and half the spin-color dimension is six. This yields the displayed integral, which is finite since the scalar numerator is of order $|p|^2$ at the sole zero of the denominator. The same limit holds for the flat thermal derivative: its Riemann sum for near-zero masses is controlled in a small momentum ball by $C/|p|$ with its thermal zero mode excluded, and is uniformly continuous away from it. For the uniform small-ball bound, shells of width $1/N$ have $O((j+1)^3)$ shifted modes on shell $j$, and the minimum norm is $\pi/N$.

Apply the finite-volume mean-value theorem between the two chosen real masses. The intermediate mass tends to zero and the one-point argument applies there without requiring a bound on a second mass derivative. The same sequential reasoning makes the derivative convergence uniform on any shrinking mass interval. The absolute value of the order-$g^2$ vacuum coefficient at the massless point itself is a separate infrared question.
