# Gaussian temporal forces against separated physical Majorana sources

OpenAI Codex. Use the physical Wilson transfer and the notation of the [running-force theorem](physical_running_force.md). At a fixed temporal bond let $F=X_{e,i}S_W/g^2$, and keep $|m|\le1/2592$. Insert complete bounded physical one-slice maps $O_1,\ldots,O_j$ in time order, with all coincident original Grassmann rows mapped together. In the cyclic thermal trace the force occupies the middle of its slab. Let $a,b>0$ be its forward and backward time distances to the nearest inserted slices; these distances include the appropriate half slab. Let $n$ be the temporal period and put
$$
 \eta=\frac{\min(a,n/2)+\min(b,n/2)}{n},\qquad
 B=1+(n^{-1}+V^{-1})\log\beta.
$$
For each fixed real $u$ and all sufficiently large $\beta$,
$$
 \left|\left\langle e^{-iuF/\sqrt\beta}\prod_t O_t\right\rangle_m
       -e^{-3u^2/4}\left\langle\prod_t O_t\right\rangle_m\right|
 \le C_u\left[(B/\beta)^\eta+\beta^{-1}\right]\prod_t\|O_t\|.  \tag{1}
$$
The products denote the original complete insertions at their chosen slices. For no insertions the vacuum bound is the order $B/\beta$ theorem already proved. If every source support has a fixed positive fractional gap from the force, $\eta$ is uniformly positive. Thus (1) tends to zero on physical logarithmic refinement for arbitrary signed bare-mass choices in the transfer interval, including a mass of order $-g_N^2$.

With one arbitrary bounded same-slice insertion $a+b=n$, so $\eta\ge1/2$ even on either endpoint of the marked bond. In particular the complex spatial-link marginal weighted by $e^{-iuF/\sqrt\beta}$ differs in full variation norm from $e^{-3u^2/4}$ times the ordinary positive one-slice marginal by at most $C_u\sqrt{B/\beta}$ when $B/\beta\le1$. This follows by taking the supremum over all bounded measurable spatial gauge tests on that slice, with vertex averaging if necessary. The same estimate times the complete row-map norm holds for every same-slice Majorana insertion with an additional arbitrary bounded spatial spectator, including same-slice Wilson loops on either endpoint.

**Placing the relative operator.** Write $T=A K A$ and $L=K^{1/2}A^2K^{1/2}$ for the two positive physical transfers. The polar isometry $W$ of $K^{1/2}A$ satisfies $K^{1/2}A=W T^{1/2}$ and identifies the positive supports of $T$ and $L$. Inserting the exact compensated one-slab characteristic between two neighboring halves gives
$$
 e^{-6s}\,T^{1/2}(I+E)T^{1/2},\qquad
 E=W^*\Big[\overline\Gamma\prod_{h\ {\rm incident\ bonds}}R_{d_h}-I\Big]W ,
$$
where $s=\beta-\beta'$, $R_{d_h}$ are its six relative electric eigenvalue operators and $\overline\Gamma$ is the local conjugation-averaged Fock rotation in the force theorem. This uses that the original sources preserve the physical spaces on their boundaries. The average is taken before commutation with the electric factors; no commutation with $A$ or the $O_t$ is used. Compression to the positive support preserves this formula. On the physical space $A$ is bounded and invertible at finite volume and the positive convolution has all electric eigenvalues strictly positive, so the polar isometry is unitary.

The relative operators commute, have positive spectrum and bounded norm at these fixed $u$. The spin operator satisfies $\|\overline\Gamma-I\|\le C_u/\beta$. The spectral marginals have $\mathbb E_{\rm el}|R_{d_h}-1|\le C_u B/\beta$. Telescoping on their common spectrum gives
$$
 E=E^*,\qquad \|E\|\le C_u,\qquad
         \operatorname{Tr}(|E|T^n)/\operatorname{Tr}T^n\le C_u B/\beta .
$$
This last estimate controls the absolute value *as an operator* inside a positive thermal state. It is stronger than just subtracting the two vacuum means.

**Two-sided estimate at the marked slab.** Let $r=\min(a,n/2)$, $s'=\min(b,n/2)$; their sum is at most $n$. Factor $E$ into its sign and the powers $|E|^{r/(r+s')}, |E|^{s'/(r+s')}$. Use these between the two neighboring stretches of empty transfer powers, keeping $T^r$ on one side and $T^{s'}$ on the other. For exponent $p=n/r\ge2$, the Araki--Lieb--Thirring trace inequality for positive factors and power $p/2\ge1$ gives
$$
 \big\||E|^{r/(r+s')}T^r\big\|_p^p
 =\operatorname{Tr}\big[(T^r |E|^{2r/(r+s')}T^r)^{p/2}\big]
 \le \operatorname{Tr}(|E|^{n/(r+s')}T^n).
$$
The same trace bound holds on the other side at exponent $n/s'$. The sign costs operator norm at most one. Since $n/(r+s')\ge1$, the right side is at most $\|E\|^{n/(r+s')-1}\operatorname{Tr}(|E|T^n)$. Apply trace Hölder to the remaining heat factors with exponents $n/(\text{their time lengths})$ and use operator norm for every $O_t$. After division by $\operatorname{Tr}T^n$ the inserted $E$ costs at most
$$
 \|E\|^{1-\eta}
 \left(\frac{\operatorname{Tr}(|E|T^n)}{\operatorname{Tr}T^n}\right)^\eta
 \prod_t\|O_t\| .
$$
At $E=0$ the assertion follows directly. Finally $|e^{-6s}-e^{-3u^2/4}|\le C_u/\beta$, and the trace with only the original bounded sources costs at most their product norm. This proves (1). The proof applies to finitely many disjoint forces on one slab by using their joint commuting relative multiplier. Physical row smearing and exterior coefficients follow by expanding the original complete slice maps and their proven norm bounds. The signed cancellation in this result includes every singular history and source contact through the original positive thermal trace; it establishes the stated mixed source estimates without resolving the individual lowest fermionic singular values.
