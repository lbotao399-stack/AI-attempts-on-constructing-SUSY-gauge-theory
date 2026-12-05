# Pairing independent physical histories at the same index and finite terminal tolerance

Issue #305, adjoint overlap C14. Input main 0dc1e61d49774492b7f992d01f386402136871b4. Li Botao, operator. OpenAI Codex, calculation. Let $T_B$ be the original fixed-rank terminal density, $p_0$ the ordinary vacuum Pfaffian, $w_\beta$ the full gauge density relative to normalized product link Haar measure $dU$, and $Z_T,Z_0$ their two integrated weights. Take two independent histories distributed with density $T_B w_\beta/Z_T$. At every cutoff, the probability that their indices agree and their fundamental terminal links agree within any fixed tolerance $\eta>0$ in suitable terminal gauge frames has a strictly positive lower bound depending only on $\eta$ and the terminal lattice. This also holds within any specified measurable subset of positive top mass when both histories are drawn from its conditional top law.

### Explicit Haar matching probability

At positive top density the original physical averaging map is injective on the kernel of $D$ by the [source-kernel identity](fixed_resolution_saturation.md). It preserves chirality; the two chiral row spaces each have dimension $r/2$, $r=12\cdot32^4$. The integer $q=\operatorname{Tr}[\mathrm{chir}(1-D)]/4$ therefore obeys $|q|\le\lfloor r/8\rfloor$ by the [index congruence](nonabelian_center_index.md). There are at most $J=2\lfloor r/8\rfloor+1$ possible labels. Fix a rooted spanning tree of the terminal lattice and gauge its links to the identity with the root frame fixed. The remaining terminal transports give $h(U)\in SU(2)^d$ with $d=3\cdot32^4+1$, subject only to a common root conjugation for a different initial gauge. These are readings of the original straight terminal products.

Use the bi-invariant fundamental angular distance, normalized so $\exp(i\theta\sigma_3)$ has distance $|\theta|$ from identity for $|\theta|\le\pi$. For $0<\eta\le\pi$ a Haar ball $A$ of angular radius $\eta/2$ about identity has volume $v=(\eta-\sin\eta)/(2\pi)$, by the radial Haar integral. On the product group let $K(h,h')$ be the Haar volume of the intersection of $hA^d$ and $h'A^d$, divided by $v^d$. Thus $0\le K\le1$ and it vanishes unless each corresponding link pair has angular distance at most $\eta$. For any finite positive measure $\nu$ on this group, Fubini and Cauchy–Schwarz in normalized Haar measure give
$$
 \iint K(h,h')\,d\nu(h)d\nu(h')
 =v^{-d}\int \left[\int{\bf1}_{hA^d}(z)d\nu(h)\right]^2dz
 \ge v^d\,\nu(SU(2)^d)^2 .
$$
Average $K$ over independent common root conjugations on each argument and call the result $\overline K$. The same inequality holds for it, by applying the previous estimate to the conjugation average of $\nu$. This construction is gauge invariant and preserves the bound and the support condition up to terminal frames. Apply it to the subprobability pushforward of the top law at each $q$. Writing
$$
 H(U,V)={\bf1}_{q(U)=q(V)}\,\overline K(h(U),h(V)),
$$
we obtain
$$
 1\ge {\mathbb E}_{T\otimes T}H\ge
 v^d\sum_{q\ {\rm index\ labels}}\mathbb P_T(q)^2\ge v^d/J .
 \tag{1}
$$
This calculation does not assume a bounded density of the terminal gauge marginal. The support event has probability at least its mean weight. Replacing the top probability by its restriction and renormalizing proves the subset assertion.

### A two-copy test in original vacuum units

Write $s(U)=T_B(U)w_\beta(U)$ and $z(U)=p_0(U)w_\beta(U)$. For any fine-link product-Haar-preserving transformation on pairs, write $z_{\rm out}(U,V)$ for the product of the two ordinary vacuum densities on its outputs. It integrates to $Z_0^2$. Examples include the coordinate exchanges and link inversions in the [temporal sewing calculation](two_copy_source_sewing.md). Set the output density to zero outside the original gauge support through its actual collars. One may also average such output densities against any fixed probability distribution on the transformations. Choose a mixture consisting of half the identity and half one such output law, with density $z_*=(z(U)z(V)+z_{\rm out})/2$. Under the matched top probability with density proportional to $H\,s(U)s(V)$ consider the bounded reading
$$
 A=\min\left(1,\frac{z_*}{s(U)s(V)}\right).
$$
Only points of positive denominator occur in this probability. Let its expectation be $a_N$. Then the two massless normalizations satisfy the explicit two-sided comparison
$$
 \min(2^{-r},1/2)\,v^d (Z_0/Z_T)^2
 \ \le\ a_N\ \le\ (J/v^d)(Z_0/Z_T)^2 .
 \tag{2}
$$
Indeed the numerator of $a_N$ is $\int H\min(s(U)s(V),z_*)\,dU\,dV\le Z_0^2$. Its denominator is between $(v^d/J)Z_T^2$ and $Z_T^2$ by (1). For the reverse inequality $T_B\ge2^{-r/2}p_0$ on every field by [terminal positivity](terminal_spectral_probability.md). Thus $\min(s(U)s(V),z_*)\ge\min(2^{-r},1/2)z(U)z(V)$. Both vacua have $q=0$ almost surely, so the integral of $H$ against their product is at least $v^d Z_0^2$ directly by the Haar overlap calculation at one label. This proves (2).

Consequently boundedness of the physical ratio at this resolution is equivalent to a uniform positive mean of $A$ among positively weighted, charge-matched pairs at fixed terminal tolerance. The upper comparison also holds using the sewn density alone. In particular if a matched-pair fraction at least $p>0$ has sewn vacuum product at least $c\,s(U)s(V)$, then $Z_T/Z_0\le[J/(v^d p\min(1,c))]^{1/2}$. All variables still have the original independent fine Haar reference before multiplication by $H$. Exact equality of the two continuous terminal gauge fields would impose a singular conditioning and is unnecessary for (1)–(2). Establishing the positive sewn fraction, or the mean margin in (2), under the actual top law remains open.
