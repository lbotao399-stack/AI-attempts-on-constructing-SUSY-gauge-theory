# Spatially summed electric Ward components throughout the thermal strip

OpenAI Codex, independent scoring reviewer. In the actual signed thermal theory take $g^2=K/\log N$, $K>0$, and any real $m_N\to0$. In the point-split temporal Ward current keep the kernel-facing coherent gluino and its adjoining elementary electric clover face, with the original curvature divided by $g$. Pair it with the complete original magnetic clover–gluino spectator divided by $g$, at a distinct time. For arbitrary deterministic spatial profiles $f,h$, uniformly at all fine time gaps $0<t<N$ from the middle of the marked electric slab to the spectator, its original ordered correlation satisfies
$$
 |C_{f,h}(t)|\le C_K\|f\|_2\|h\|_2,qquad
 |\partial_t^r C_{f,h}(t)|\le C_K\|f\|_2\|h\|_2
                 \frac{r!}{\min(t,N-t)^r}.                           \tag{1}
$$
Profiles use counting norms on a fine spatial slice. The same result holds for each backward difference with $\min(t-r,N-t)$ in the denominator when $t>r$. In particular the original **unsmeared, zero-spatial-momentum sum** of these current components against a magnetic spectator at one fixed site obeys a bound $C_{K,r,\tau}N^{-r}$ after $r$ time differences for $t/N$ in a compact subinterval of $(0,1)$. All fixed clover, endpoint and Clifford coefficients of the chosen terms are retained.

Indeed temporal gauge, followed by the physical polar transformation in the [kernel-facing insertion](signed_electric_ward_antipode.md), gives the marked multiplier
$$
 D_f=-\frac{2i}{\sqrt\beta}\sum_{x\;{\rm spatial\ sites}} f(x)
           \sum_{a\;{\rm adjoint\ colors}} J_{e(x),a}c_x^a
$$
or its creation counterpart for each fixed coherent spin component. Either the left or the right generators are used at the marked endpoint. In a fixed orientation the bond $e(x)$ depends injectively on the site. Interior clover placement can shift the common time gap by a half-step, already reflected by using its actual slab middle. For different sites the electric coefficients commute and the respective canonical modes anticommute with each other's adjoints, so the mixed-site anticommutators vanish. At one site each generator has norm at most the spin $j$ on that sector, and each canonical mode has norm one. Squaring the sum of the three colors by Cauchy–Schwarz therefore gives
$$
   D_f^*D_f+D_fD_f^*\le\frac{C}{\beta}
       \sum_{x\;{\rm spatial\ sites}} |f(x)|^2 d_{e(x)}^2 .
$$
The [full electric Casimir estimate](signed_electric_casimir_tail.md) bounds its thermal expectation by $C\|f\|_2^2$. Its high-representation restriction $d_{e(x)}>A\beta$ in each term instead costs $o(1)\|f\|_2^2$ in the thermal squared norm. The finite collection of different corners, directions or coherent spin coefficients can be summed after the separate estimates. The magnetic spectator $B_h$ has both thermal squared norms bounded by $C\|h\|_2^2$ by the [magnetic source calculation](magnetic_ward_time_bound.md).

In a positive transfer eigenbasis the absolute sum over the two insertions at $t+iy$ is bounded by Cauchy–Schwarz with weights $\lambda_i^{N-t}\lambda_j^t$. Their arithmetic upper bound $(1-t/N)\lambda_i^N+(t/N)\lambda_j^N$ uses both orientations of the two thermal squared norms. Truncation in the full electric spectrum and then monotone tail estimates justify convergence for the raw unbounded insertion. The resulting holomorphic strip function is bounded by $C\|f\|_2\|h\|_2$ for every imaginary part, and the high contribution by $o(1)\|f\|_2\|h\|_2$. Cauchy's formula on interior disks gives (1), and integration over translated unit intervals gives the difference bound. For zero spatial momentum take $f=h=N^{-3/2}$. Translation invariance turns the normalized double spatial sum into the single sum over the sink with the spectator at the spatial origin.

In terms of the original two-sided current this includes the forward-facing two corners of $F_{0i}$ at the lower split endpoint with the upper coherent $\psi$, and the past-facing two corners at the upper endpoint with the lower coherent $\bar\psi$. Temporal parallel transport of the gluino and the based plaquette orientation are restored as in the kernel calculation. The same bound applies to the corresponding facing terms of the unsplit electric clover–gluino. The remaining coherent halves, corners in a neighboring slab and signed cancellations between different currents are separate pieces of the full Ward mass.
