# A strict comparison with the original plaquette factor

Here $N$ is any fixed even side at least two, $V=N^4$, $\beta\ge0$ and the vacuum angle is zero. Let $B$ be a closed binary background. Denote the **undivided** coefficient with all $12V$ coordinate insertions in increasing site, spin and color order by $G_B$. The only surviving term of the positive-exponent Grassmann exponential is its constant term. Thus for **every** bare mass, including zero,
$$
 G_B=\int\prod_p W_\beta((-1)^{B_p}U_p)\,dU.
$$
The same number is $Z_{B,1}$ because $D_1=1$ and the stipulated orientation gives $\operatorname{Pf}(C)=1$. These are two separate evaluations. We use the top source at zero mass in its own right. This is a microscopic, volume-filling coefficient.

We prove that $G_B<G_0$ for every nonzero class. This uses the actual bump, Wilson exponential, compact links and product probability Haar. It also separates a single parity-zero magnetic period from zero for a concrete original coefficient. The alternative test weight in [FlatHaar.md](FlatHaar.md) is unnecessary for this result.

## Transfer without a fermion transfer assumption

Use [gauge_weight.md §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/gauge_weight.md) for positivity of the central kernel. Pick any one direction as transfer time. In the double-wrap representative the spatial bits $b$ correct the same spatial plaquettes on each slice. The three incident bits $k$ correct temporal plaquettes only at the last temporal wrap, on the respective spatial outgoing seams. With time axis four the order is $b=(b_{23},b_{13},b_{12})$, $k=(b_{14},b_{24},b_{34})$, as in [theta_response_dec29/flux.md §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/theta_response_dec29/flux.md).

On the product Haar space of $E=3N^3$ spatial links let $P$ be site gauge averaging and $M_b$ multiplication by the square root of the product of the $E$ corrected spatial weights. Use the unchanged convolution kernel
$$
 K(X,Y)=\prod_{l} W_\beta(X_l Y_l^{-1}),\qquad T_b=P M_b K M_b P.
$$
It is $K$ that is positive by the cited Gram proof. Consequently $T_b$ is positive, self-adjoint and trace class. The spatial seam flip $S_k$ acts by multiplying each chosen direction's wrapping links by minus one. It is a unitary involution. It commutes with $P$ by centrality, with $M_b$ by flatness of the seam and with $K$ by simultaneous sign cancellation. Gauge averaging commutes with $K,M_b$ too.

Expand the trace into independent slice Haar integrals. Each pair of adjacent square roots supplies exactly one spatial density. On an edge $l=(x,y)$ the endpoint gauge transformations give the argument $h_x X_l h_y^{-1}Y_l^{-1}$ with $h$ the integrated temporal links. On the closing transfer only, the substitution $S_kX$ contributes exactly the desired signs. This proves
$$
 G_{b,k}=\operatorname{Tr}(S_k T_b^N).
$$
Equivalently split the cyclic product into two Hilbert–Schmidt factors and use their kernel trace identity, valid also at $N=2$. There is no temporal gauge fixing or missing holonomy. This argument uses the gauge integral left by saturation. It asserts no positive transfer for the coupled overlap.

## Eight strictly positive characters

For $r\in\mathbb F_2^3$, set $\Pi_r=2^{-3}\sum_k (-1)^{r\cdot k}S_k$. Orthogonality makes these the eight mutually orthogonal character projectors. Put
$$
 a_0=\int W_\beta(U)dU,\qquad
 a_1=\tfrac12\int W_\beta(U)\operatorname{Tr}(U)dU.
$$
Both are strictly positive, even at $\beta=0$, by the open positive core and positive trace throughout the collar. For each selected axis take the unnormalized trace of a straight once-winding loop. Let $\psi_r$ be their product, with empty product one. The loops can share vertices but their stored edges are disjoint. The vector is gauge invariant, has $S_k$ character $(-1)^{r\cdot k}$, and has norm one by independent Haar products and the fundamental character norm. Centrality gives $\int W_\beta(U)U^{\pm1}dU=a_1 1$. Integrating each edge shows
$$
 K\psi_r=\kappa_r\psi_r,\qquad
 \kappa_r=a_0^{E-N|r|}a_1^{N|r|}.
$$
Every spatial background admits exactly corrected flat wraps. Indeed extend its bits by zero time bits, use the even-label Pauli construction and discard the fourth wrap. Thus $M_b>0$ in an open neighborhood. A traceless loop can be made nonzero by changing its own wrapping edge slightly. These changes are independent, so $I_{b,r}=\int M_b|\psi_r|^2>0$. Decomposing $M_b\psi_r$ along $\psi_r$ and its orthogonal complement and using positivity gives $\langle\psi_r,T_b\psi_r\rangle\ge\kappa_r I_{b,r}^2$. Spectral Jensen for the unit vector and the positive trace now give
$$
 \widehat G_{b,r}=2^{-3}\sum_k(-1)^{r\cdot k}G_{b,k}
 =\operatorname{Tr}(\Pi_r T_b^N)
 \ge (\kappa_r I_{b,r}^2)^N>0 .
$$
In particular $[G_{b,k+k'}]_{k,k'}$ is strictly positive definite. For $k\ne0$,
$$
 G_{b,0}-G_{b,k}=2\sum_{r\cdot k=1}\widehat G_{b,r}>0 .
$$
Choose a time direction incident to any remaining nonzero period and remove all bits touching it. Each step strictly increases the integral and decreases the number of nonzero bits. After at most three steps the class is zero, proving the comparison. This does not require $G_{b,k}>0$ for every odd class on coarse lattices.

## Explicit finite constants and vacuum consequence

For example take $a=1/8192$, $u=a/(8N)$ and
$$
 w_* =\frac{\exp[\beta(1-1/(2\cdot960^2))-8/3]}{24\cdot960^3},\quad
 L=\frac{w_*}{24\cdot960^3},\quad c=1-1/(2\cdot120^2).
$$
By [quantitative_normalization.md §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/quantitative_normalization.md), the plaquette factor on the $1/960$ ball is at least $w_*$ and a radius-$u$ fundamental ball has Haar mass at least $u^3/24$. Hence $a_0\ge L$ and $a_1\ge c L$. For each selected traceless wrap $Q$ replace its loop edge by $\exp(-a Q)Q$ so the trace has magnitude $2\sin a\ge a$. Other selected wraps have magnitude two already. On the product of radius-$u$ edge balls about this altered slice every corrected spatial chord is at most $4a+4u<1/960$. Each trace changes by at most $2Nu=a/4$. Thus
$$
 I_{b,r}\ge (a/2)^{2|r|} w_*^{E/2}(u^3/24)^E.
$$
Together these bounds give a positive explicit gap without a uniform physical limit.

For the single Majorana vacuum the spectral law gives
$m^{6V}G_0\le Z_{0,m}$ and $Z_{B,m}\le G_B$ on $[0,1]$. Thus $Z_{0,m}>Z_{B,m}$ whenever $m>(G_B/G_0)^{1/(6V)}$. For any fixed nontrivial even background the difference is a nonzero polynomial in $m^2$ of degree at most $3V$, by A09 and the spectral mass law. There are at most $3V$ positive coincidences at fixed $N,\beta$. This argument alone leaves $m=0$ in the even classes undecided. The separate [fixed-size comparison](WeakCoupling.md) handles mass zero for sufficiently large $\beta$ at fixed $N$. No positive mass is used to define a massless denominator.
