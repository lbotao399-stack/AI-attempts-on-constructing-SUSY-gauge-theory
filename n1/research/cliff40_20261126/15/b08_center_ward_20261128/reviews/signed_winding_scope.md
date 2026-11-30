# Signed temporal windings and the odd transfer sector

Independent AI review by OpenAI Codex, Issue #149, Wilson–Majorana, input `e56f33f3f18fef24e06d9416cb5a92d15b91253a`. Take spatial period $N$, thermal length $N\le n\le N^c$ with fixed $c\ge1$, and $\beta/\log N$ tending to a positive finite limit. Use the [four-dimensional Neumann forest](conditional_angular_forest.md) at $d=u/\beta$, $u=4803/10000$, and its [signed mass removal](../physical_period/signed_temporal_decay.md) on $-b/\beta\le m\le1/2592$, $0\le b<u$.

**Twisted determinant.** Let $A_w$ be the auxiliary Wilson matrix $D+dP$ with temporal fugacity $w$ inserted on the wrap edge in the forward matrix elements (row $t+1$, column $t$) and $w^{-1}$ in the reverse ones. The site projection $P$ selects defective boxes. At $|w|=1$ each open time box gauges this flat phase away, so the same flagged boxes work at every unitary twist. The physical orientation is positive at the two real seams by adding a positive scalar mass and continuing to large mass through strictly accretive matrices. On the whole unit circle, $\gamma_5$-Hermiticity pairs the nonreal eigenvalues and every real eigenvalue is positive. Hence $\det A_w>0$ there.

As in the signed proof take $\theta,\eta>0$ with $(1-\theta)u-\eta>b$, and $e^\alpha=1+m+[(1-\theta)u-\eta]/\beta$. Distribute $\log|w|/n$ equally on the time links by similarity. Each temporal spin projector has norm one and the two projectors have orthogonal ranges, so perturbing the unitary-twisted operator costs at most $e^\alpha-1$ when $|\log|w||\le\alpha n$. The tilted real part dominates $\theta W_{w/|w|}+\eta/\beta$ where $W_{w/|w|}$ is the covariant half-Laplacian with that spin twist. Positive scalar heat domination gives the same four-dimensional site bound on $N^3\times n$. Indeed the scalar return factor on a periodic axis has bound $C[(1+t)^{-1/2}+1/N]$ for a side of length at least $N$. For heat time $t>N^2$ the resolvent integral also has $e^{-\eta t/\beta}$. The volume factor in the integrated forest estimate becomes $nN^3 e^{-c'\beta^2}=o(1)$.

In a local analytic branch of the uniformly distributed twist the logarithmic derivative $w\partial_w\log\det A_w$ has magnitude at most $12nN^3(\beta/\eta)e^\alpha/n$. This is the inverse norm times the dimension times the derivative norm of the two temporal hops. The determinant is single-valued and nonzero throughout the annulus. Its winding on the unit circle vanishes by positivity, so the constant Laurent coefficient of its logarithmic derivative vanishes. If $H=12N^3\beta e^\alpha/\eta$, each nonconstant coefficient of index $k$ has magnitude at most $He^{-|k|\alpha n}$. Integrating the Laurent series from $-1$ to $w$ gives, for $|\log|w||\le\alpha'n$ with $\alpha'=\alpha-\epsilon/\beta>0$,

$$
\left|\log\frac{\det A_w}{\det A_{-1}}\right|
\le 2H\sum_{k\ge1}\frac{e^{-k\epsilon n/\beta}+e^{-k\alpha n}}{k}=o(1).
$$

Here and below choose $\epsilon>0$ fixed and small enough that $\alpha'n\to\infty$. The argument requires thermal lengths large relative to $\beta\log N$ for the stated uniform determinant prefactor.

**Border and seam.** In a balanced choice of the $2j$ external slots, let $b_t$ count rows minus columns at time $t$ and $S_t=\sum_{s=0}^t b_s$, so $S_{n-1}=0$. The seam precedes the first marked time in cyclic order. On the fugacity integration circle choose real increments $h_t$ with $|h_t|\le\alpha'$, $\log|w|=\sum_t h_t$. On the nonwrap edges choose $f_{t+1}-f_t=h_t$. Conjugating by $e^{f_t}$ distributes the modulus to all edges including the seam. A border of the unconjugated inverse contributes the factor $e^{-\sum_t f_t b_t}$; every diagonal defect site occurs once in each variance. In Cauchy's formula for Laurent coefficient $k$, the additional factor is $e^{-k\sum_t h_t}$. Summation by parts gives $\sum_t f_t b_t=-\sum_t h_t S_t$. Choosing $h_t=\alpha'\operatorname{sgn}(k-S_t)$ therefore gains

$$
\exp\!\left[-\alpha'\sum_{t=0}^{n-1}|k-S_t|\right].
$$

The determinant prefactor on this circle has the uniform bound just proved. Every tilted border has the same heat Gram bound as in the mass-removal proof, so summing internal coordinate subsets on a fixed defect-variable disk costs $e^{C d v}$, with $v$ the number of defective sites. The external factors are $C^{2j}\prod_i\min(\sqrt\beta,s_i^{1/4})$ for unit rows supported on $s_i$ spatial sites.

For the parity of $k$, write $L_k$ for the total length of gaps on which $k-S_t$ is odd. The two values of $L_k$ are the complementary alternating sums, including zero gaps between coincident marks. Since $|S_t|\le j$ and $L_k\le n$,

$$
\sum_t|k-S_t|\ge L_k+n\max(0,|k|-j-1).
$$

The shift by one matters. For $j=1$, take $S_t=1$ on $n-1$ bonds and $S_t=0$ on the remaining bond. For $k=2$ the cost is $n+1$ and $L_2=n-1$. Summing either parity costs at most $2j+3+2/(e^{\alpha'n}-1)$ in front of $e^{-\alpha'L_k}$, which is absorbed by a constant per row for $j\ge1$. For $j=0$ the cost is $n|k|$ and the odd parity gains $e^{-\alpha'n}$. In the finite determinant expansion I independently enumerated 1,800 choices of row and column sets through two marked pairs on circles of lengths three through eight. All 5,833 nearest-neighbor permutation terms obeyed the individual edge identity that net forward flow equals $k-S_t$. The separate [symbolic replay](../physical_period/check_signed_winding.py) passed 252,400 flow checks, 81 distributed twists and both Pfaffian divisions including a singular seam.

**Physical Pfaffians.** Let $F_{\pm}(z)$ be the two oriented vacuum Pfaffians of $A_{\pm1}-zdP$ divided by the *same* positive auxiliary Pfaffian at $w=-1$. Let $p_{\pm}(z)$ be the corresponding undivided marked polynomials in these units. At the two real seams the balanced bordered determinant gives $F_\pm p_\pm$, including at a physical zero by polynomial extension. Half-sum and half-difference select the two winding parities of that determinant. The unmarked half-difference bounds $F_+^2-F_-^2$ by $C e^{-\alpha'n+C d v}$ on each fixed disk. For unseparated individual polynomials the same minor estimate and scalar minimum-modulus division give $|p_\pm|\le C^{2j+1} e^{Cdv}\prod_i\min(\sqrt\beta,s_i^{1/4})$ there. At zero $F_-(0)=1$ and $F_+(0)>0$.

Apply the [minimum-modulus lemma](../physical_period/signed_temporal_decay.md#a-scalar-minimum-modulus-estimate) to $(F_++F_-)/(F_+(0)+F_-(0))$ on successive fixed disks. First divide $F_+^2-F_-^2$ on a circle outside radius 8 and extend the resulting bound for $F_+-F_-$ to the whole radius-8 disk by the maximum principle. Then take a circle of radius between one and two for the same sum. There use

$$
(F_++F_-)(p_+\pm p_-)
=2(F_+p_+\pm F_-p_-)-(F_+-F_-)(p_+\mp p_-).
$$

The last product gains the full $e^{-\alpha'n}$, sufficient for either $L_k\le n$. Dividing and extending to $z=1$ preserves each complementary alternating exponent and costs at most $C e^{C d v}$ in addition to the row factors. All defect constants are independent of $j$. The integrated defect moment tends to one and the signed antiperiodic vacuum divided by the reference auxiliary vacuum tends to one. The fixed-field combinations of Pfaffian-weighted rows use the same Wilson integration and signed vacuum normalization. [Seam-resolved theorem](../physical_period/signed_winding.md)

**Spectral bound at polynomial thermal length.** Write $T=M_g K M_g$ for the [positive physical transfer](../../b08_complete_current_energy_20261128/current/sources/source_transfer_theorem.md) and $\Lambda_\pm$ for the tops of its parity sectors. The unmarked odd estimate at $n=N^6$ gives $p_-(n)=\operatorname{Tr}_-T^n/\operatorname{Tr}T^n\le C e^{-\alpha'n}$. To control the one-step trace uniformly, the spatial Fock factor and its inverse have norm at most $e^{C N^3}$ for these hopping parameters. In formula (3) of the transfer proof the one-particle factors and inverses are uniformly bounded; a skew pairing generator splits unitarily into at most $3N^3$ two-mode terms of bounded norm. The spatial Wilson multipliers then give $\|M_g^{\pm1}\|\le e^{C(1+\beta)N^3}$. The convolution trace equals $2^{6N^3}W(1)^{3N^3}$. The gauge-invariant even trial vector $M_g^{-1}|0\rangle$ has Rayleigh quotient at least $(\int W)^{3N^3}/\|M_g^{-1}\|^2$. Since $\log[W(1)/\int W]\le 2\beta$ for the Wilson factor,

$$
\log\frac{\operatorname{Tr}T}{\|T\|}\le C(1+\beta)N^3,\qquad
\left(\frac{\Lambda_-}{\|T\|}\right)^n
\le p_-(n)\frac{\operatorname{Tr}T}{\|T\|}.
$$

For large $N$ the right side is below one, hence $\|T\|=\Lambda_+$. The cost after taking logarithms and multiplying by $\beta/n$ vanishes. Let $m\to m_*$, then send $\theta,\eta,\epsilon$ down to zero. This yields

$$
\liminf_{N\to\infty}\beta\left[\log(\Lambda_+/\Lambda_-)-\log(1+m)\right]
\ge \frac{4803}{10000(1+m_*)}.
$$

At $m=-12/(25\beta)$ it implies $\liminf_N\beta\log(\Lambda_+/\Lambda_-)\ge3/10000$. The even-sector excitations and the relative signed electric and magnetic Ward rows require separate estimates.
