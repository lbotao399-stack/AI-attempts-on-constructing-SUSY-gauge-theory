# Quantitative trace ideals for the complete finite hopping perturbation

Keep the [two-sided inverse comparison](two_sided_hopping_scale.md), its bare masses and its positive good event. Let $P$ select a box of radius $C_A R$ in the common rooted frame, containing every affected endpoint. Let $V_U$ and $V_0$ denote the finite *source* changes of the hopping matrix in actual and flat original gauge fields for a fixed smooth background at fixed real amplitude. Their norms are at most $C_{A,s}/R$. Write $G_U,G_0$ for the compressed original and free massless inverses. For $R\le g^{-1/4}$ the product $H_U=G_U V_U$ and its free counterpart $H_0=G_0V_0$ satisfy, in the good-event $L^p$ norm of the normalized absolute vacuum, for $p\ge2$,
$$
 \big\|\,\|H_U-H_0\|_{S_1}\,\big\|_{L^p}
             \le C_{A,s}p g R^4,\qquad
 \big\|\,\|H_U-H_0\|_{S_2}\,\big\|_{L^p}
             \le C_{A,s}p g R^3.                                    \tag{1}
$$
The same bounds hold for the supremum of the product changes on linear interpolation between the two skew covariances and between the two quadratic perturbations. Here $S_1$ and $S_2$ are the trace and Hilbert–Schmidt norms. Constants may depend on $K,C_0$ in the stated signed interval.

**A common cutoff for every row.** Take $L=\lceil g^{-1/2}\rceil$ and one smooth cutoff $\eta$ on the patch around the root. It is one within radius $L$, zero outside $2L$, and changes by $C/L$ per edge. In the exact two-sided identity use the row matrix $F=P G_0^{\rm full}\eta$ and column matrix $F'=\eta G_0^{\rm full}P$; the superscript denotes the massless free inverse on the infinite lattice used inside the patch. Truncate and extend the rows by zero to the torus; the torus seam lies outside their support. Put $D=D_W(U,m)$, $E=P-FD$, $E'=P-DF'$, interpreting the rectangular selectors on their proper sides. Since the whole source box is strictly within radius $L/2$ eventually, the result is exactly
$$
               G_U-G_0=E F'+E D^{-1} E'.                              \tag{2}
$$
Cutoff commutators are now supported in a common radius-$L$ annulus at distance at least $L/2$ from each marked endpoint. The dyadic row estimates of the two-sided comparison therefore hold unchanged with this cutoff. More generally each error row or column has the good-state $L^{2p}$ norm of its accretive energy-dual norm bounded by $C_A\sqrt{p g}$: each absolute face chord has $L^{2p}$ norm $C\sqrt p g$ by the [one-face exponential moment](rooted_plaquette_reflection.md), and the positive scalar form majorization applies by Minkowski in $L^p$ and Hölder to its two site envelopes. Summing the shells gives $C(L^{-1}+\sqrt p\,gL+[\sqrt p\,g(1+R)+|m|]\log(2L))$. The same result holds for rows of $E'$.

Write $D^{-1}=D_{\rm H}^{-1/2} W D_{\rm H}^{-1/2}$ on the good set, with $D_{\rm H}=(D+D^*)/2>0$ and $\|W\|\le1$. The sum of squared row dual norms is the **squared Hilbert–Schmidt norm** of $E D_{\rm H}^{-1/2}$; its $L^p$ norm is at most $C_A p g R^4$. The same holds for $D_{\rm H}^{-1/2} E'$. Schatten and probability Hölder thus bound the trace norm of the second term in (2) in $L^p$ by $C_A p g R^4$. There is no price of a further square root of the box dimension in this estimate.

For the first term use the nearest-neighbor expression following from $G_0^{\rm full}D_0=I$ for the free massless Wilson operator $D_0$:
$$
 E F'=P G_0^{\rm full}[D_0,\eta]\eta G_0^{\rm full}P
      -P G_0^{\rm full}\eta (D-D_0)\eta G_0^{\rm full}P .
$$
On the transition annulus the Hilbert–Schmidt norm of each free factor between the source box and this annulus enlarged by one hop is at most $C_A R^2/L$, since its entries cost $C L^{-3}$. The cutoff commutator has norm $C/L$. Their trace-norm product is at most $C_A R^4 L^{-3}$.

For the second product use a rank-one decomposition at each of the original changed hops (and each diagonal mass entry), retaining the finite spin and color multiplicities. At site $y$ the $L^p$ cost of the hopping variation is at most $C\sqrt p\,g(1+|y|)+C|m|$ by the ordered-coordinate tree filling. The accompanying trace norm is the product of the Euclidean norms of the free column and row from that hop to the source box. Each is at most $C$ everywhere since $(1+|z|)^{-3}$ is square summable on the four-dimensional lattice. For $|y|>2C_A R+4$, each also costs at most $C_A R^2(1+|y|)^{-3}$. The inner vertices therefore contribute at most $C_A\sqrt p\,g R^5$. The outer shells contribute at most
$$
 C_A R^4\sum_{r\ge c_A R\;{\rm radial\ shells}}
             (1+r)^3(1+r)^{-6}
                        [\sqrt p\,g(1+r)+|m|]
       \le C_A\sqrt p\,g R^3+C_A |m|R^2 .
$$
This proves a trace-norm bound for (2) of $C_A(pgR^4+\sqrt p\,g R^5+R^4L^{-3})$. Multiplication by $V_U$ (or either endpoint or any convex combination of the two source changes) costs $C_{A,s}/R$.

The other contribution $G_0(V_U-V_0)$ to the desired product difference also admits a one-hop rank-one decomposition. Each free column is square summable with norm at most $C$, and each change has $L^p$ cost $C_{A,s}\sqrt p\,g(1+R)/R$. Summing the $O_A(R^4)$ links gives $C_{A,s}\sqrt p\,gR^4$. This proves the trace part of (1).

For the Hilbert–Schmidt bound, the pointwise proof of the two-sided comparison gives the $L^p$ estimate
$$
 C_A g\left[p+\frac{\sqrt p R}{(1+|x-w|)^2}\right]
$$
for each entry of (2). Square, sum in the finite box, and use Minkowski in $L^{p/2}$. The Hilbert–Schmidt $L^p$ bound for (2) is $C_A g[p R^4+\sqrt p R^3\sqrt{\log(2R)}]$. Multiplying by $C_{A,s}/R$ costs $C_{A,s}p g R^3$. For $G_0(V_U-V_0)$ each column has only a fixed number of affected hops before application of $G_0$, and its resulting $L^p$ Euclidean norm is at most $C_{A,s}\sqrt p\,g$. Summing squared column costs gives $C_{A,s}\sqrt p\,gR^2$. Interpolation follows from $(G_0+t(G_U-G_0))(V_0+t(V_U-V_0))-G_0 V_0=t(G_U-G_0)[(1-t)V_0+t V_U]+tG_0(V_U-V_0)$ with the same estimates uniformly in $0\le t\le1$.

**Finite amplitude and continuum zero modes.** Away from such zeros the free finite-source matrix $I+H_0$ has uniformly bounded inverse. At a zero of complex nullity $k$, the [zero-mode stabilization](uv_hopping_zero_mode_lift.md) and its finite-rank inverse formula express $(I+H_0)^{-1}$ as a uniformly bounded operator plus an operator of rank $k$ and norm $C_{A,s}R$. For a matrix difference $D'$ the rank part satisfies $\|B D'\|_1\le\sqrt{k}\,\|B\|\|D'\|_{S_2}$. Hence (1) bounds the trace norm of the **relative** product error on the interpolation in $L^p$ by $C_{A,s} p g R^4$, also at all continuum zeros.

When $g R^4\to0$, this implies convergence of the expectation of the real deformed/free local Pfaffian ratio to one on the good event. In detail its relative determinant has modulus at most the exponential of the relative trace norm. On the event where the uniform interpolation norm is below $1/2$, logarithmic differentiation of the polynomial square root along the interpolation gives a relative error tending to zero (equivalently apply the convergent relative logarithm and fix its sign by continuity). The complement tends to zero in probability by (1); the $Cp gR^4$ bounds give a uniform exponential moment, and indeed the exponential of any fixed multiple of the norm tends to one in $L^1$ by expanding in powers and using $p^p/p!\le e^p$. This bounds the exceptional relative response even for arbitrarily large source perturbations. The original bad-set complementary-minor bound in the [quantitative finite-background comparison](quantitative_hopping_finite_background.md) still applies, since $\varepsilon\le C e^{-c_K(\log N)^2}$ dominates its $\exp(C R^4[1+\log R+\log(1/g)])$ loss on this interval. The extra $R^{-k/2}$ in the free lower bound at a zero is harmless.

Consequently for every fixed real amplitude, on $R\to\infty$ and $R=o(g^{-1/4})$ the original signed logarithm differs from the full free finite-background effective action by $o(1)$. Its accumulated logarithmic coefficient is the complete $\int |F(sA)|^2/(12\pi^2)+k/2$ in the conventions of the zero-mode theorem, including the true Wilson seagulls and all ordered nonlinear vertices. For $R=g^{-1/4}/\log(1/g)$ this gives an explicit interval with $\log R/\log\log N\to1/8$.
