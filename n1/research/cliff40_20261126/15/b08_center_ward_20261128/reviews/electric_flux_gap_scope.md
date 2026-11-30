# Independent check of the finite-volume electric flux gap

Fix the full adjoint field, the spatial torus side $N_s$, $\beta>0$ and two admissible spatial face arrays $b,b'$ on consecutive time slices. In the [center transfer](../physical_period/center_time_separator.md) choose one incoming spatial representative and an outgoing representative of relative winding zero. Generate arbitrary outgoing winding $h\in\{0,1\}^3$ by the three flat spatial seam cochains, each supported on positive links in one coordinate direction crossing its fixed coordinate cut. None changes a spatial plaquette. For fixed temporal link signs a seam changes precisely the $N_s^2$ temporal plaquettes crossing that spatial cut in its own direction. These three sets of faces are pairwise disjoint, including where the corresponding spatial cut planes intersect. Thus the vacuum weight at fixed temporal signs is
$$
 C\exp\left[\sum_{i\;\mathrm{spatial\ axes}}J_i(-1)^{h_i}\right],
 \qquad C>0,\quad |J_i|\le\beta N_s^2 .
$$
Each $J_i$ is the sum of $\beta$ times the actual signed half-traces on that one seam. A different reference winding only changes signs of these three numbers or the character convention.

Let $K_t^r$ denote the spatial face-array matrix after summing this layer's temporal signs and Fourier transforming its $h$ variable. For each fixed temporal sign configuration the $h$ sums give $8C\prod_i\cosh J_i$ at $r=0$, and multiply that value by $\prod_{i:r_i=1}\tanh J_i$ at $r$. Since the former is positive, summing over the temporal configurations gives the entrywise bound
$$
 |K_t^r(b,b')|\le q^{|r|} K_t^0(b,b'),\qquad q=\tanh(\beta N_s^2)<1 ,
$$
where $|r|$ counts its nonzero components. Expand each chronological trace as a sum over the same cyclic face-array paths. The pathwise triangle inequality gives the factor $q^{n|r|}$ at temporal extent $n$, with all gauge-orbit and uniform-lift multiplicities identical. In particular the zero-character integrand is strictly positive on each adjoint field. Individual nonzero character integrands may have either sign.

For real $m>0$ the original antiperiodic temporal Pfaffian is strictly positive on every adjoint field. Integration followed by division by the zero-character vacuum gives
$$
 0<\frac{\operatorname{Tr}_{\rm phys}(\Pi_rT^n)}
          {\operatorname{Tr}_{\rm phys}(\Pi_0T^n)}\le q^{n|r|}.
$$
The lower strictness follows from injectivity of the positive transfer and a nonzero vector in each sector: multiply the empty color-singlet Fock vector by the product of fundamental loop traces in the directions selected by $r$. The Fourier insertion is the actual physical projector $\Pi_r$ by the original seam twist and the adjoint independence of the Pfaffian. For fixed $N_s,\beta,n$, continuity of the original finite-volume integrals in $m$ and the same injectivity extend the displayed inequality to $m=0$. For the massless extension the argument asserts no positive lower odd-parity gap.

At fixed $N_s,\beta,m$ the $n$th root of each trace tends to the largest eigenvalue $\Lambda_r$ of $T$ in its flux sector, since $T$ is positive and trace class and these sectors are nonzero. Thus $\Lambda_r/\Lambda_0\le q^{|r|}<1$ for $r\ne0$. Every global top state belongs to $r=0$. An original neutral current maps a ground state to the same flux sector; an odd current reverses its fermion parity. At positive mass the ground parity is even by the massive seam estimate below. The odd $r=0$ gap is at least the global even-to-odd gap.

There is a joint bound at $m>0$. The [original fixed-field temporal seam calculation (2)](positive_endpoint_parity.md) gives
$$
 \left|\log\frac{\operatorname{Pf}_{\rm periodic}}
                       {\operatorname{Pf}_{\rm antiperiodic}}\right|
 \le C_m N_s^3 (1+m)^{-n}
$$
on the identical adjoint field. The ordinary trace in flux $r$ minus the parity-inserted flux trace equals twice its odd trace. The fixed-field algebra uses the same character factor on both temporal fermion closures. Take the absolute value of their Pfaffian difference, use the last inequality, then apply the absolute $r$-character bound. Dividing by $\operatorname{Tr}(\Pi_0T^n)$ gives an upper bound $q^{n|r|}[\exp(C_m N_s^3(1+m)^{-n})-1]/2$ for the odd trace ratio. At $r=0$ its exponential decay makes every top state even. Taking $n$th roots now gives
$$
 \frac{\Lambda_{r,\rm odd}}{\Lambda_{0,\rm even}}
 \le\frac{q^{|r|}}{1+m}.
$$
This does not compare the odd maximum in a nontrivial flux sector with the odd maximum in the trivial flux sector. The full-vacuum inequality also does not change the sign of a conditional Ward numerator. Along logarithmic running $q$ depends on the growing spatial area, so this strict finite-volume flux gap alone yields no positive cutoff-uniform continuum flux mass.
