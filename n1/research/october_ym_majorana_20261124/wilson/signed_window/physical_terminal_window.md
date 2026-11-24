# The unlifted signed mass window at fixed physical terminal resolution

Li Botao, human operator. OpenAI Codex. Let $V_0$ and $V_j$ count the fine and terminal sites after $j\ge1$ side-three blocks. Keep the fine thermal signs, the $81$-path gauge kernels at $\beta=4/g^2$, and any prescribed terminal field. Use the [unlifted Wilson estimate](sign.md) with its original $d_0$, box side $L=\lfloor1/(64\sqrt{d_0})\rfloor$, and $\varepsilon=V_0 2^{-2L^4}<1/2$. It applies when the fine periods are at least $2L$. Let $h=m+d_0>0$. For a zero pinned terminal gluino use $p=2/(3^j-1)$; for an integrated terminal gluino use $p=0$. Set

$$
\delta=\frac{\varepsilon}{(1-\varepsilon)^2}
        \exp(8\beta V_j)(1+p/h)^{6V_j}.
$$

When $\delta<1$ the *physical signed partition* $Z_m(V)$ at each terminal field $V$ is positive and satisfies

$$
1\le\frac{Z_{\rm abs}(V)}{Z_m(V)}
      \le\frac{1+\delta}{1-\delta},\qquad
\frac{\int F_{j,k}\,d\mu_V}{Z_m(V)}
      \le h^{-k}\frac{1+\delta}{1-\delta}.                         \tag{1}
$$

Here $d\mu_V$ contains all physical gauge weights with prescribed terminal links and the common scalar contact when pinned. The norm $F_{j,k}$ is that of the complete unnormalized alternating tensor of $2k$ original fine rows for $D_W(m)+pQ_{(j)}^\dagger Q_{(j)}$. The estimate includes saturation. It permits arbitrary intermediate rough fields and either sign of the fine Pfaffian on exceptional histories.

**Only terminal factors enter the comparison.** The last normalized kernel for one link is $\exp[\beta q]/Z(\beta a)$, where $a$ is the norm of the average of the $81$ transports, $|q|\le a\le1$, and $Z(t)$ is the one-link Haar integral. The logarithmic derivative of $Z$ belongs to $[-1,1]$, being an expectation of a unit quaternion coordinate. Consequently

$$
\frac{e^{-\beta}}{Z(\beta)}
\le \frac{e^{\beta q}}{Z(\beta a)}
\le \frac{e^{\beta}}{Z(\beta)}.
$$

There are $4V_j$ such factors. After replacing them by one endpoint of this interval, all earlier gauge transitions integrate to one for any remaining function of the original links alone. This costs a ratio $e^{8\beta V_j}$ even when the prescribed field is rough.

Write $F_k$ for the *unpinned* original tensor norm. The unitary skew charge form on the $12V_j$ terminal coordinates is a sum of $6V_j$ disjoint normalized two-forms in a unitary basis. Pull their rows back through $Q_{(j)}$. Each has norm one. Expanding the pin in the original finite Berezin exponential gives the pointwise comparison, with $F_l=0$ for $l>6V_0$,

$$
 F_{j,k}\le\sum_{i=0}^{6V_j}\binom{6V_j}{i}p^i F_{k+i}.
$$

The sum is over the number of selected terminal pairs. Absolute values remove the orientation signs but keep all complement minors. This is also valid at an exact zero of either Pfaffian.

On the good set $H_0>d_0 I$ the fine matrix $D=D_W(m)$ has $\operatorname{Re}D\ge hI$. Its inverse has nonnegative real part. In particular $I+pQ_{(j)}D^{-1}Q_{(j)}^\dagger$ has every singular value at least one. The determinant lemma and positive Pfaffian orientation along the entire real interval of pin strengths $[0,p]$ give $P_{\rm pinned}\ge P_{\rm unpinned}>0$ on this set. Let $G$ be the integrated positive good vacuum with the chosen pin and prescribed terminal field. Omitting the common contact in numerator and denominator, it is at least $(e^{-\beta}/Z(\beta))^{4V_j}(1-\varepsilon)Z_{\rm abs,unpinned}$.

In the original unpinned gauge weight the bad set costs at most $\varepsilon$ under every $F_l$ law. On its complement $F_l\le h^{-l}P_{\rm unpinned}$, hence its unpinned bad integral is at most $\varepsilon h^{-l}Z_{\rm abs,unpinned}/(1-\varepsilon)$. Apply the pointwise binomial comparison and the upper last-kernel endpoint. The prescribed bad integral of $F_{j,k}$ is at most $G\delta h^{-k}$. On the good set its integral is at most $Gh^{-k}$ by accretivity of the pinned matrix. Thus $Z_m(V)\ge G(1-\delta)$ and (1) follows. Multiplying the bounds by physical row norms or the supremum of a gauge spectator preserves them. Explicit exterior terminal contacts are supplied by the [repeated normalized Gaussian](../intrinsic/iterated_cycle_body.md).

**Physical cutoff.** On the cubic fine torus take $a=\ell/N$, $g_N^2=K/\log N$, with $\ell,K>0$ fixed. For any fixed $0<\eta<1$ and $m\ge-(1-\eta)d_0$, one has $h^{-1}\le C_{K,\eta}(1+\log N)$, $L^4\ge c_K(\log N)^2$ at large $N$. If $V_j/\log N\to0$, including blocking to a fixed positive physical cell size, then for some $c'_K>0$ and all sufficiently large $N$,

$$
\delta\le \exp[-c'_K(\log N)^2].
$$

Indeed $8\beta V_j=(32/K)V_j\log N$, and the binomial cost in its logarithm is at most $6V_j\log(1+C_{K,\eta}(1+\log N))$. Both divided by $(\log N)^2$ tend to zero. The result reaches the original negative interval of width proportional to $g_N^2$ at every such terminal resolution. The [unrestricted-depth conditional estimate](prescribed_terminal_sources.md) applies also when the number of terminal cells grows faster, with its own $g_N^4$ interval.

For each point-source odd pairing as in the [spatial estimate](pinned_propagation.md), the good integral divided by $Z_m(V)$ costs the off-diagonal propagator bound of that proof times $(2k-1)!!\min(1,h)^{-(k-1)}/(1-\delta)$, using one spatial factor and ordinary norms for the other pairs. The bad integral costs $h^{-k}\delta/(1-\delta)$. In particular the same separated $a^{-3}$ two-gluino conclusion holds on this larger prescribed-terminal window. Its endpoint still lies closer to zero than the [computed first-block thermal scalar zero](../mass_root/physical_one_loop.md).
