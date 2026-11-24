# A strictly positive polynomial gauge law with bounded local action

The [local gauge-law proof](local_gauge_law.md) holds for the thermal spin convention and its stated signed window. Every translated side-$L$ cube embeds when the periods are at least $2L$, and its Neumann test has the same $2^{-2L^4}$ bound under each source comass measure. Site and edge multiplicities are $L^4$ and $(L-1)L^3$. The real accretive lower bound on their common good set $J$ continues each oriented Pfaffian to positive mass. The dimension $12V$ gives $3V$ times the scalar trace-log approximation error. Each $D^\dagger D$ has hopping range two; each trace retains the spin signs on its closed words. The two exceptional terms in (5) bound the original source comass and the absolute vacuum separately, including singular configurations and field-dependent rows.

There is a strictly positive real-analytic gauge density consisting only of the Wilson energy and polynomial traces, without box factors. Its additional action per fine site is bounded by $C(1+\log N)$ on the physical refinement below. It preserves the physical signed partition and the source expectations up to explicit errors.

## Bounded polynomial spectral filter

Write $0<h=m+d_0<M=9$, $d=h/2$, $a=6V$ and $0<\varepsilon=V2^{-2L^4}<1/2$. Use the base logarithm polynomial $P_n$ and its full trace-log error $D_n(d)$ from the local theorem with lower endpoint $d$ in place of $h$. For $x=M^2\sin^2(\theta/2)$ set $\theta_u=2\arcsin(u/M)$, $\theta_*=(\theta_h+\theta_d)/2$, and $j=\lceil16\pi M/h\rceil$. Convolve the $2\pi$-periodic indicator $1_{|\theta|\le\theta_*}$ with the normalized Fejér kernel
$$
 K_j(\theta)=\frac1j\left[\frac{\sin(j\theta/2)}{\sin(\theta/2)}\right]^2,
 \qquad \frac1{2\pi}\int_{-\pi}^{\pi}K_j(\theta)\,d\theta=1 .
$$
The result $b(x)$ is in $[0,1]$ and is an even trigonometric polynomial of degree $j-1$ in $\theta$, hence a polynomial in $x$. With $t=(\theta_h-\theta_d)/2\ge h/(2M)$ the omitted normalized kernel tail is at most $\pi/(jt)\le1/8$: use $\sin(|\theta|/2)\ge|\theta|/\pi$ for $|\theta|\le\pi$ and integrate $\pi^2/(j\theta^2)$. Therefore $b\ge7/8$ on $[0,d^2]$ and $b\le1/8$ on $[h^2,M^2]$.

For an integer $s\ge1$ use the polynomial
$$
 B_s(x)=\sum_{\substack{s\le i\le2s-1\\{\rm binomial\ counts}}}
 {2s-1\choose i}b(x)^i[1-b(x)]^{2s-1-i}.
$$
It lies in $[0,1]$ and has degree at most $(2s-1)(j-1)$. On the upper band it is at most $2^{2s-1}8^{-s}\le2^{-s}$. On the lower band its complement has the same bound by binomial symmetry, hence $B_s\ge1/2$ there. With $A=4\log(aM/h)$ the unnormalized new law is
$$
 d\widetilde\nu
  =\exp\!\left[-\beta E+\tfrac14\operatorname{Tr}
         [P_n(D^\dagger D)-A B_s(D^\dagger D)]\right]dH.              \tag{1}
$$
It is positive on every configuration and analytic in every compact gauge link. Its closed words have length at most $2\max(n,(2s-1)(j-1))$. The real numbers defining the convolution are independent of the gauge field.

## Global bound by all unnormalized complementary minors

Let $Z_m$ be the original signed vacuum, $Z_{\rm abs}$ its absolute vacuum and $\widetilde Z$ the integral of (1). Put $E_{n,s}=D_n(d)+3V A2^{-s}$. On $J$ all singular values are at least $h$, so the ratio of the new density to the positive physical density lies between $e^{-E_{n,s}}$ and $e^{E_{n,s}}$. Write $s_1\ge\cdots\ge s_a\ge0$ for the paired singular values of the physical skew form $CD$, counted once per pair. Unitary charge preserves the singular values. At $s_i\ge d$ the new scalar factor per pair is at most $s_i e^{D_n(d)/(6V)}$. Below $d$, the base polynomial is bounded above by $\log M^2+D_n(d)/(3V)$: below the logarithm's lower approximation endpoint the Chebyshev argument exceeds one and every negative Chebyshev summand decreases. The penalty per pair is $-A B_s(s_i^2)/2\le-A/4$. Thus for $r=M e^{-A/4}=h/a$, globally
$$
 e^{\operatorname{Tr}(P_n-A B_s)(D^\dagger D)/4}
 \le e^{D_n(d)}\prod_{i=1}^{a}(s_i+r)
 \le e^{D_n(d)}\sum_{\substack{0\le k\le a\\{\rm source\ pairs}}}
                      {a\choose k}r^k F_k.
$$
Here $F_k=s_1\cdots s_{a-k}$ is the [exact unit-row comass](minor_domination.md), also at singular fields; $F_a=1$. Each comass's *own* rare-event bound implies
$$
 \frac{\int_{J^c} e^{-\beta E}F_k\,dH}{Z_m}
 \le\frac{\varepsilon h^{-k}}{(1-\varepsilon)(1-2\varepsilon)} .
$$
Indeed the good set carries $1-\varepsilon$ of its own comass, there $F_k\le |P_m|h^{-k}$, and $Z_{\rm abs}/Z_m\le(1-2\varepsilon)^{-1}$. This works simultaneously for each integer $0\le k\le a$, with the displayed constant independent of $k$. Consequently
$$
 \frac{\widetilde\nu(J^c)}{Z_m}\le
 b_{n}:=\frac{e^{1+D_n(d)}\varepsilon}{(1-\varepsilon)(1-2\varepsilon)},
 \qquad (1+r/h)^a=(1+1/a)^a\le e .
$$
No sign assertion was made on $J^c$. The physical exceptional mass is bounded there in absolute value by $\varepsilon Z_m/(1-2\varepsilon)$. Hence, with
$$
 T_{n,s}=\frac{e^{E_{n,s}}-1+\varepsilon}{1-2\varepsilon}+b_n ,
$$
the full absolute variation of the difference of the unnormalized signed physical and new positive measures, divided by $Z_m$, is at most $T_{n,s}$. In particular $|\widetilde Z/Z_m-1|\le T_{n,s}$. Changing the new normalization costs a further $T_{n,s}$ for a spectator bounded by one, giving normalized error at most $2T_{n,s}$.

## Original sources and physical range

For $2k$ unit rows use the skew part of the local theorem's inverse polynomial $G_n$ with lower endpoint $d$ and error parameter $e_n=2e^{-2nd/M}$. On the whole compact domain $\|G_n\|\le W_n:=2n/M$. Indeed $p_n(0)=1$ and $|p_n|\le1$ on $[0,M^2]$. The polynomial Markov inequality gives $|p_n'|\le2n^2/M^2$. At singular value $u>0$ the unskewed kernel has multiplier bounded by $\min(2/u,2n^2u/M^2)\le W_n$, including its zero limit. Taking the skew part does not increase its norm. Its compressed Pfaffian on arbitrary unit rows is bounded by $W_n^k$ through orthonormalization.

On $J$ the original covariance differs from this polynomial by at most $e_n/h$. Telescoping the matchings bounds the difference between their row Pfaffians by $h^{-k}(2k-1)!!\,k e_n(1+e_n)^{k-1}$. For every gauge spectator of norm at most one, first normalize both integrals by the original $Z_m$. On $J$ change the density with the true row Pfaffian fixed, then change that Pfaffian using the new good mass at most $e^{E_{n,s}} Z_m/(1-2\varepsilon)$. On $J^c$ use the two separate exceptional estimates above. Normalizing the new integral by $\widetilde Z$ costs at most $T_{n,s} W_n^k$. Thus the full absolute coefficient error is bounded by
$$
 h^{-k}\left[
 \frac{\varepsilon}{(1-\varepsilon)(1-2\varepsilon)}
 +\frac{e^{E_{n,s}}-1}{1-2\varepsilon}
 +\frac{e^{E_{n,s}}(2k-1)!!\,k e_n(1+e_n)^{k-1}}{1-2\varepsilon}
 \right]+(b_n+T_{n,s})W_n^k .                                       \tag{2}
$$
The same estimate covers gauge-dependent unit rows. General uniformly bounded norms contribute their product.

Take $n=\lceil(2M/h)(\log N)^2\rceil$ and $s=\lceil(\log N)^2\rceil$ on the physical refinement with $m\ge-(1-\eta)d_0$, fixed $0<\eta<1$, $|m|\le1$. Then $h^{-1}=O(1+\log N)$, $A=O(1+\log N)$, $j=O(1+\log N)$, and (2), $T_{n,s}$ and the relative vacuum error decay faster than every power of $N^{-1}$ at fixed source degree. The physical interaction diameter is $O(\ell(1+\log N)^3/N)$. There is also a uniform bound on each site's additional action: for the base logarithm set $c=(M+d)^2/4$, $q=(M-d)/(M+d)$ and $z_d(x)=(M^2+d^2-2x)/(M^2-d^2)$. On all $0\le x\le M^2$ one has $q^i|T_i(z_d(x))|\le q^i T_i(z_d(0))=(1+q^{2i})/2\le1$. The spectral norm of the polynomial in (1) is therefore at most $|\log c|+2(1+\log n)+A$. Each site-diagonal trace divided by four is bounded by three times this quantity, which grows at most as $C(1+\log N)$. No control of the absolute expansion coefficients of the individual closed words, or identification of the resulting continuum gauge flow, is required for the signed-vacuum and source reduction.
