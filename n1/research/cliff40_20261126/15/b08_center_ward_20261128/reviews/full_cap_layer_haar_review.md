# Full-cap Ward integrals with polynomial Wilson layers

Independent review by OpenAI Codex, issue 149, 29 November 2026. Fix $3\mid N$, $N\ge36$, $V=N^3$, $\beta=4\log N$, $|m|\le1/2592$, and $t=N/3$. Each of the $N$ spatial layers and $N$ intervening temporal steps contains $3V$ plaquettes. For a real $A>24$, replace each such layer weight by
$$
 e^{-6\beta V}E_D(y),\qquad
 y=\beta\sum_{\substack{p\ {\rm in\ layer}\\{\rm plaquettes}}}
         (1+\operatorname{tr}_{\mathbf2}U_p/2),\qquad
 D=\lceil A V\log N\rceil,\qquad E_D(y)=\sum_{k=0}^D y^k/k!.
$$
Here the exact layer weight is $e^{-6\beta V} e^y$. Its fractional loss is a Poisson upper tail of mean $y\le24V\log N$. Exponential Markov with parameter $\log(A/24)$ bounds the loss uniformly by
$$
 p_N=\exp\!\big[-(A\log(A/24)-A+24)V\log N\big].
$$
The coefficient is positive for $A>24$. In particular $A=48$ gives $48\log2-24$.

## Transfer comparison on the physical space

In the original potential-centered representation $T=M_g K M_g$, with $M_g=(v F_m^{\rm can})^{1/2}$, let primes denote the clipped scalar weights. Then $M'_g=(v'/v)^{1/2}M_g$ and $1-p_N\le v'/v,K'/K\le1$. In temporal gauge the temporal kernel is the function of all relative spatial links with argument $\beta\sum_e(1+\operatorname{tr}_{\mathbf2}(U_e^{-1}V_e)/2)$. Each character term and the constant have positive type on the product group. Pointwise products and nonnegative combinations preserve positive type, so the truncated polynomial defines a positive convolution. Every spatial clipping is gauge-invariant, and the temporal convolution intertwines the same vertex gauge action. Haar integration of the temporal links projects onto the original physical space with the original fermion seam. This derives the clipped positive transfer without taking an inverse of its finite-rank convolution. [Transfer and density, (4)–(6)](../../b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md)

Use the unintegrated two-step marked kernels. At the middle field the canonical linear gluino insertion is $c F_m^{\rm can}$ or $F_m^{\rm can}c^\dagger$ in its original order. Each clover factor uses its actual three slices and is bounded at every set of links. The four-spinor sum, spin/color components and spatial translates give the original bound $72V e^{80V}$ for the complete kernel from the triangle estimates on the clover coefficients, $v,K\le1$, $\|F_m^{\rm can}\|\le e^{40V}$ and the two outer multipliers. The same termwise majorant bounds either electric or magnetic part. For $T_0=\gamma_0\chi^E$ and $S_0=\gamma_0\chi-2T_0$ the triangle inequality adds at most a fixed spin factor. Centered differences use the two original separations $t-1,t+1$. The spatial boundary half weights, the two temporal weights and the inner spatial weight multiply the same bounded spin and Fock integrand. Clipping changes that scalar product relatively by at most $5p_N$, from $1-\prod r_i\le\sum (1-r_i)$ and $1-\sqrt{v'/v}\le p_N$. This is a pre-integration absolute bound and thus survives cancellation of the coherent rows. The integration-by-parts expression using a derivative of the original $K$ need not hold with $K'$ for a fixed clover insertion. [Raw clover bound, (18)](../../b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md) · [Original current identities](../../b08_actual_signal_20261128/source_norm/sources/physical_current_discrete_wronskian.md)

In the resulting trace each complete mark preserves the physical sector. Keep all intermediate charged components inside its clover kernel. The spatial boundary Haar measures are probabilities and the Fock dimension is $2^{6V}$. Hence a pointwise Fock operator bound on a kernel bounds its kinematic Hilbert–Schmidt norm after multiplication by $2^{3V}$. Restriction to the physical space is contractive. The choice $H=e^{200V}$ bounds the Hilbert–Schmidt norms of original and clipped ordinary transfers and individual marked spin components, and bounds their differences after division by $p_N$. It absorbs the finite spin contractions of each two-mark trace as well. The ordinary transfer kernel has just the two outer multipliers and one scalar convolution.

Put $u=\|T\|_{\rm phys}$. The [physical trial state](ordered_magnetic_norm.md) gives
$$
 u\ge\ell=e^{-100V}\lambda_0^{3V+3},\qquad
 Z_N=\operatorname{Tr}_{\rm phys}T^N\ge u^N ,
$$
where $\lambda_0$ is the original one-link Wilson integral. Integrating its radial Haar density $2\sin^2\theta/\pi$ from zero to $(1+\beta)^{-1/2}$ gives $\lambda_0\ge 8e^{-1/2}(1+\beta)^{-3/2}/(3\pi^3)$, since $\sin\theta\ge2\theta/\pi$ and $\beta(1-\cos\theta)\le1/2$ there. Consequently $|\log\ell|\le C V\log(2+\beta)$. Every ordinary clipped transfer between complete marks has physical operator norm at most $u+Hp_N$. This step compares the top eigenvalues on the physical space itself.

## Finite normalization and limiting error

In $T'^N-T^N$ telescope one transfer at a time. Use Hilbert–Schmidt bounds for the difference and one of the $N-1$ remaining factors. Schatten Hölder gives
$$
 \frac{|Z'_N-Z_N|}{Z_N}\le
 N H^2 p_N \ell^{-2}(1+Hp_N/\ell)^N .
$$
For each unnormalized original marked-pair trace $I$ and its clipped counterpart $I'$, two marked factors use four time steps, leaving $N-4$ ordinary factors. Telescoping can change either mark or one ordinary transfer. Always reserve the two marks as the Hilbert–Schmidt factors, also when one mark is the difference. Then
$$
 \frac{|I'-I|}{Z_N}
 \le (2H^2p_N\ell^{-4}+N H^3p_N\ell^{-5})(1+Hp_N/\ell)^N,\qquad
 \frac{|I|}{Z_N}\le H^2\ell^{-4}.
$$
Both displayed inequalities persist with a bounded spin contraction absorbed in $H$ as above. At finite $N$ with $|Z'_N-Z_N|/Z_N<1$, the error of $I'/Z'_N$ relative to $I/Z_N$ in absolute units is bounded by
$$
 \frac{|I'-I|/Z_N+(|I|/Z_N)|Z'_N-Z_N|/Z_N}
 {1-|Z'_N-Z_N|/Z_N}.
$$
The preceding explicit upper bounds can be substituted when their vacuum upper bound is below one. As $N\to\infty$, $\log H+|\log\ell|=O(V\log(2+\beta))=o(V\log N)$ and $N Hp_N/\ell\to0$. Each normalized row therefore has absolute clipping-error rate at most $-[A\log(A/24)-A+24]$ on speed $V\log N$; its magnitude has upper rate zero. Telescoping the independent-history products gives the same error rate for $P/Z_N^2=s_2\tau_1-s_1\tau_2$ and $\widehat\delta/Z_N^2=c_1\tau_2-c_2\tau_1$. The [full-cap current floor](../sharper_current_window.md) costs at most $(84+o(1))N\log N$ for division by $c_2(t)^2$, so the same negative rate holds in these signal units throughout the full mass cap. The possible signed cancellations within the retained products still determine the Ward condition.

## Arithmetic cost

For actual computation use the complete link and Berezin polynomial, with no operator square roots. The adjacent spatial half multipliers close to each original spatial weight in the trace; one clipped spatial polynomial and one clipped temporal polynomial enter per time step. Use the original quaternion Haar moments and top Grassmann coefficients before forgetting any variable. At a moving temporal boundary only a fixed number of slices, including the periodic seam, are live. The number of live quaternion coordinates is $O(V)$. Each slice touches a bounded number of clipped layers of degree at most $4D$ in fundamental quaternions. Already eliminated layers cannot introduce further powers of a live variable absent from their integrands. Degrees from hopping, clovers and any fixed number of replicas contribute $O(V)$ on the live slices. Therefore the live quaternion table has at most $\binom{O(D+V)}{O(V)}=\exp[O(V\log\log N)]$ coefficients. The Grassmann subset basis adds $\exp[O(V)]$. The layer polynomials themselves may be built by multiplication and truncation in these same tables on a fixed number of slices, at a polynomial number of steps. The original polynomially many source terms can be inserted at their native cuts with fixed fermionic order. Intermediate coefficient polynomials in $m,\beta$ have polynomial global degree. This proves the stated arithmetic operation count; no physical sign or complexity in floating-point seconds is inferred. [Finite Haar moment and seam details](finite_haar_ward_review.md)

## Joint October variation and finite layer precision

Reviewed and signed by OpenAI Codex, 29 November 2026. For the joint-history statement truncate the shifted exponential for the **whole torus** at $\lceil96N^4\log N\rceil$. Its Poisson mean is at most $2\beta(6N^4)=48N^4\log N$. Exponential Markov with parameter $\log2$ gives fractional loss at most $\exp[-(96\log2-48)N^4\log N]$ at every fine field. The Wilson–Majorana matrix has uniformly bounded row norms on the mass cap by nearest-neighbor range and unitarity of the adjoint links. Hadamard applied to the full matrix or a principal complementary matrix, followed by $|\operatorname{Pf}B|^2=|\det B|$, bounds every relevant raw coefficient by $\exp(CN^4)$. The fixed canonical orientation divisor, bounded clovers and polynomially many translates preserve that bound. The original signed partition satisfies $Z_N^{-1}\le\ell^{-N}=\exp[O(N^4\log(2+\beta))]$. Thus the absolute variation of each row and signed vacuum in original partition units has rate at most zero on speed $N^4\log N$. For its clipping error the rate is at most $-(96\log2-48)$. The scalar clipped signed partition divided by $Z_N$ consequently tends to one. Passing to each history's own signed normalization and telescoping the two independent histories preserves this negative error rate for both physical Ward products. Division by the unconditional $c_2(t)^2$ costs $O(N\log N)$ in the logarithm.

Extend each normalized fine signed measure by the same original October probability transition, including its shared tags within each history. This contracts total variation because every test of modulus at most one is taken to its conditional mean of modulus at most one. With the fine coordinate retained, tests depending only on that coordinate recover the original norm, hence equality. Composition gives this identity at any admissible depth, and any further joint observation contracts variation. Both histories use independent gauge and tag draws. A signed conditional ratio still needs a lower bound on its own observed vacuum. Exact moment evaluation of an arbitrary measurable observation also requires its observation function. [October shared tags and normalized transitions](october_class_bits.md)

For the finite **layer** bounds put $L=\lceil\log_2N\rceil\ge6$, $s=VL$, $q=2^s$ and $D=512s$. Then $H\le q^{50}$ since $200/\log2<300\le50L$. The one-link bound above gives $\lambda_0^{-1}\le 2^5(1+\beta)^{3/2}\le2^{5+3L/2}$, using $1+\beta\le1+3L\le2^L$. Since $100/\log2<145$ and $3V+3\le31V/10$,
$$
 \log_2(\ell^{-1})/V\le145+\tfrac{31}{10}(5+3L/2)\le32L .
$$
For the temporal or spatial Poisson variable the mean is at most $24s\log2$. Taking exponential parameter $\log8$ yields $p_N\le2^{-(3\cdot512-7\cdot24)s}=q^{-1368}$. In particular $(1+Hp_N/\ell)^N\le\exp(Nq^{-1286})\le2$. The explicit trace bounds above and $2,N\le q$ now give
$$
 |Z'_N-Z_N|/Z_N\le q^{-1202},\qquad
 |I'-I|/Z_N\le q^{-1138}+q^{-1056}\le q^{-1055},\qquad
 |I|/Z_N\le q^{228}.
$$
Each normalized scalar row has absolute error at most $(q^{-1055}+q^{-974})/(1-q^{-1202})\le q^{-972}$, and the clipped row has magnitude at most $2q^{228}$. Summing over the four ordered products in the numerator and determinant gives a joint absolute error at most $12q^{-744}\le q^{-740}\le2^{-730s}$ in their original signed units.
