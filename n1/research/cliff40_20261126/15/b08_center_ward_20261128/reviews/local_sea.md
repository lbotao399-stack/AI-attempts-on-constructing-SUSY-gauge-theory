# Independent review of the spatially restricted sea and the October push

Human operator Li Botao. Independent AI reviewer OpenAI Codex, scope_review, 29 November 2026 in Los Angeles. Original Wilson–Majorana B08.3, issue 149. I checked the coordinating author's use of the [temporal marginal](temporal_marginal.md) with the [October packet's polynomial determinant and covariance construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/polynomial_bosonic_source_reduction.md). The estimates below use the total-variation norm of a signed measure equal to its total absolute mass, including tensor comass under the integral.

Let $V=N^4$ and let $G$ be the event that all boxes pass the spatial plaquette test. Write $\epsilon<1/2$ for its proved complementary probability bound under *each* absolute comass $F_k$, including $F_0=|P_m|$ for the oriented vacuum Pfaffian. Here $0\le k\le6V$ and $P_m$ uses the normalized Majorana orientation. These estimates hold with all temporal links fixed arbitrarily; $G$ depends only on spatial links. On $G$ the original Wilson operator $D$ has $\operatorname{Re}D\ge hI$ with $h=m+d>0$ in the reviewed negative window, and $\|D\|\le M=8+1/2592$. Set $A=CD$ with the original unitary charge matrix $C$, and $H=A^\dagger A=D^\dagger D$. Its spectrum on $G$ lies in $[h^2,M^2]$. There $P_m>0$ and $\log P_m=\operatorname{Tr}\log H/4$, including all $12V$ spin-color degrees.

**Truncation.** Write $r=(M-h)/(M+h)$. On the spectral interval, the degree-$J$ Chebyshev truncation of $\log x$ has uniform scalar error at most $2r^{J+1}/[(J+1)(1-r)]$: substitute $x=(M+h)^2(1+2r y+r^2)/4$ and expand the logarithms of $1+r e^{\pm i\arccos y}$. The trace and Majorana factor enlarge this bound by $3V$. Use the positive density given by the original Wilson weight times the exponential of the truncated log-Pfaffian on $G$, with zero density outside $G$. If the logarithmic error is at most $\delta$ on $G$, the ratio of the two *unnormalized* positive sea factors lies in $[e^{-\delta},e^\delta]$.

With $T_J$ the first-kind Chebyshev polynomial, put

$$
 r_J(x)=\frac{T_J((M^2+h^2-2x)/(M^2-h^2))}
               {T_J((M^2+h^2)/(M^2-h^2))}.
$$

Since $r_J(0)=1$, $(1-r_J(x))/x$ is a polynomial of degree at most $J-1$. For $h^2\le x\le M^2$, its residual has magnitude at most $\theta=2r^J$, by $T_J[(r+r^{-1})/2]=(r^J+r^{-J})/2$. Apply this polynomial at $H$ and postmultiply by $A^\dagger$. The resulting covariance is skew under ordinary transpose, including at singular fields: in the unitary skew normal form $A=U\operatorname{diag}(s_j E)U^T$ with $E$ a real skew unit $2\times2$ matrix, it is the congruence by $\overline U$ of the blocks $-s_j[(1-r_J(s_j^2))/s_j^2]E$, with the quotient interpreted polynomially. On $G$ its distance from $A^{-1}$ in operator norm is at most $\theta/h$.

For a compressed skew matrix on $2k$ orthonormal rows, differentiating its Pfaffian pairs the variation with its cofactor operator in a trace with prefactor $1/2$. Thus its derivative in a direction of norm $u$ has absolute value at most $ku$ times the $(k-1)$st power of the original norm. Polynomial continuity gives the same derivative bound on singular compressions. Linear interpolation of the two covariances gives

$$
 \left|\operatorname{Pf}_{2k}(\text{polynomial covariance})
       -\operatorname{Pf}_{2k}(A^{-1})\right|
 \le h^{-k}[(1+\theta)^k-1]\le h^{-k}(e^\delta-1)
$$

as soon as $6V\theta\le\delta$. This bound holds simultaneously at every admissible degree as a separate comass bound, also for measurable gauge-dependent row choices. For example $0<\delta\le1$ and

$$
 J\ge\max\left(4L+4,\frac{M}{2h}\log\frac{12VM}{h\delta}\right)
$$

suffice for both truncations because $1-r\ge h/M$ and $r\le\exp(-2h/M)$. Here $L$ is the lower box side from the temporal-marginal proof.

**Normalized error.** Write $Z$ for the original signed vacuum integral, $Z_0$ for its absolute integral, and $Z_G$ for its integral on $G$; the last integrand is positive. Moving the exact signed degree-$2k$ measure to the normalized exact good sea costs one bad integral and one normalization error. The bad comass integral costs at most $\epsilon Z_{F_k}/Z$. On $G$ the inserted covariance has comass at most $h^{-k}$ and $|Z_G-Z|\le\epsilon Z_0$. Using $Z_0/Z\le(1-2\epsilon)^{-1}$ and $Z_{F_k}/Z\le h^{-k}/[(1-\epsilon)(1-2\epsilon)]$ gives the total cost

$$
 h^{-k}\,\frac{\epsilon[1+(1-\epsilon)^{-1}]}{1-2\epsilon}.
$$

Replacing the normalized good sea by the normalized polynomial sea costs at most $h^{-k}(e^{2\delta}-1)$. In fact its cost is at most $2h^{-k}\tanh(\delta/2)$. To see this, the density ratio against the good sea is $W/\mathbb E W$ for $e^{-\delta}\le W\le e^\delta$. The secant upper bound on $|W-\mathbb E W|$ at the two endpoints, maximized over the allowed mean, gives the latter constant. Replacing the inserted covariance under the polynomial probability costs the preceding $h^{-k}(e^\delta-1)$. These verify the proposed total error and give the stronger bound

$$
 h^{-k}\left[
 \frac{\epsilon[1+(1-\epsilon)^{-1}]}{1-2\epsilon}
     +2\tanh(\delta/2)+e^\delta-1\right].
$$

For the joint, unfixed law use the same unnormalized integral inequalities integrated over temporal Haar and only then normalize. This accounts for the change in the temporal marginal. A normalized October gauge transition contracts this integrated error: a bounded outgoing mark pulls back to its conditional mean at the *same* incoming field as the fermion insertion, with no increase in supremum norm. Iteration gives the same conclusion at any finite depth. A fixed outgoing configuration with an additional Bayes normalization requires a separate lower bound on its likelihood. [October marked push](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e0e4f72639e84002fb0f0be4a149721ce29d8c09/n1/research/october_ym_majorana_20261124/october/OctoberMarkedPushIntegral.lean)

**Range and trace evaluation.** $H$ has hopping range two; each application costs $O(V)$ arithmetic operations. Traced polynomial terms use closed walks of length at most $2J$, and the covariance polynomial followed by $A^\dagger$ has range at most $2J-1$. The support restriction is the product of individual good-box indicators. Its box diameter is at most $4(2L-1)$; hence with $J\ge4L+4$ the entire restricted sea, including that hard constraint, admits range $2J$. The fixed box partition need not preserve single-site translations. Along the negative window, $1/h=O(\beta^{7/6})$ and, for error $\delta=N^{-p}$ with fixed $p>0$, $J=O((\log N)^{13/6})$ suffices.

Color each cyclic coordinate so that distinct points at periodic distance at most $2J$ get different colors. Greedy coloring uses at most $4J+1$ colors per coordinate, including across the seam. Use the four-color tuple on the torus. For each combined color and each of the twelve internal basis entries, sum its basis vectors at all sites of that color. Its quadratic form with the truncated polynomial equals the sum of the corresponding diagonal entries, since every off-diagonal pair of those sites is at graph distance greater than $2J$. Summing the quadratic forms gives the exact trace of the polynomial in exact arithmetic. Its three-term recurrence costs $O(VJ)$ per probe; the total cost is $O(VJ^5)$ and probes can be streamed. This establishes a deterministic trace evaluation cost. It does not bound the cost of sampling the resulting interacting polynomial sea. The Ward endpoint signs and physical renormalization-group closure remain open. Additional Map 1.5.0 credit is zero.
