# The Majorana vacuum normalization throughout an October gauge history

Use a thermal cubic fine Wilson lattice with $V=N^4$ sites, one adjoint Wilson gluino of fixed bare mass $m>0$ and $g^2=K/\log N$, $K>0$. The same proof works when $g^2\log N$ stays in a compact positive interval. This includes the finest coupling of the [selected October pure history](../../october/selected_history_comparison.md) at fixed physical period. Write $P(U)>0$ for the oriented original Majorana Pfaffian and $P(I)$ for its value at flat links with the same spin seam. Start the **same** fine-to-coarse gauge transitions either with the normalized pure Wilson law $\mu$ or with the physical gauge law $\nu=P\mu/\mathbb E_\mu P$. Use any finite sequence of the actual [October normalized transition kernels](../../october/SignedKernel.lean). The statements also hold for the SUSY repository's own normalized gauge kernels when the outgoing fermions are integrated. Let $p_j,q_j$ be the respective **unnormalized** output densities at depth $j$ for the pure and the Majorana inputs, including their complete fine partitions. Let $C(m)$ denote the explicit double integral in the [intensive vacuum calculation (1)](positive_sea_vacuum_coefficient.md). For every fixed $\eta>0$, under either full history law,
$$
 \limsup_{N\to\infty}\frac{1}{Vg^2}
  \log\Pr\!\left(\max_{j\;\mathrm{visited\ depths}}
     \left|\frac{\log(q_j(U_j)/p_j(U_j))-\log P(I)}{Vg^2}-C(m)\right|>\eta\right)
 =-\infty .                                                        \tag{1}
$$
There is no factor for the number of stages. The comparison includes the final physical scale at the normalization in (1); the reference density is the pure density produced by those precise kernels.

**Real determinant exponents.** For any compact interval of real $t$ enlarge it to contain zero and one. In the proof of the [massive pressure coefficient](positive_sea_vacuum_coefficient.md) allow the normalized tilt $P^t$ for every $t$ in that interval. This costs only interval-dependent constants: accretivity gives $m^{6V}\le P\le (m+12)^{6V}$ with the original charge orientation, so its real powers have positive integrable densities with logs bounded in modulus by $C_{m,t}V$. The half-stiffness pure pressure comparison with all translated bounded source tests therefore keeps its $O_{m,t}(1/\beta)$ mean plaquette defect uniformly on the interval. The local rooted hopping series for $V^{-1}\log P$ is summable with the same $4/(4+m)<1$ and has the same flat leading value, also under the intermediate real exponents joining zero to $t$. Integrating that expectation over the exponent proves that each translated source tilt cancels the leading matter pressure just as in the positive exponent proof, so the Maxwell fixed-patch distribution, the sharp mean plaquette and uniformly integrable scaled squared chords follow in every such law. The second variation of the rooted hopping word is then independent of that exponent, since it uses the same limiting Maxwell covariance; the polynomial-in-length summability proof is unchanged. These steps, or the sequential compactness proof in that calculation, give uniformly in $t$
$$
 \log \mathbb E_\mu P^t
       =t\log P(I)+t Vg^2 C(m)+o_{m,t}(Vg^2).
$$
The complete $P$ is used in every tilted partition. In particular for the fine normalized likelihood $L=P/\mathbb E_\mu P$,
$$
           \log\mathbb E_\mu L^t=o_{m,t}(Vg^2)                      \tag{2}
$$
for each real $t$. For the two normalized fine laws both relative entropies are $o(Vg^2)$: Jensen bounds $\mathbb E_\nu\log L$ by $\log\mathbb E_\mu L^2$ and $-\mathbb E_\mu\log L$ by $\log\mathbb E_\mu L^{-1}$. Both entropies are nonnegative.

**The full selected chain.** Order labels $0,\ldots,d$ from coarse to fine. Set $L_j=\mathbb E_\mu[L\mid U_0,\ldots,U_j]$. Given $U_j$, the coarser transitions are independent of the fine initial likelihood; hence this is a function of $U_j$ alone. Exact push and the common normalization imply
$$
              L_j=\frac{q_j(U_j)}{p_j(U_j)\mathbb E_\mu P}.
$$
This positive process is a martingale in the indicated filtration. For $a>1$, $L_j^a$ and $L_j^{-a}$ are nonnegative submartingales. Doob's elementary crossing bound and (2) give
$$
 \Pr_\mu\{\max_j |\log L_j|>s Vg^2\}
   \le e^{-a s Vg^2}\big(\mathbb E_\mu L^a+\mathbb E_\mu L^{-a}\big).
$$
Under the full physical path measure the inverse $1/L_j$ is the conditional likelihood of the pure path law; its endpoint moments are $\mathbb E_\nu L^{\pm a}=\mathbb E_\mu L^{1\pm a}$. Use the same bound and then allow any fixed $a$ to increase after the limsup. This proves (1) by the unnormalized scalar pressure formula. Kernel positivity and normalization are the only October transition properties used; density ratios need only be defined on the common full-probability sets.

**Conditional changes at the actual blocks.** Let $H(\cdot\mid\cdot)$ denote probability relative entropy. For $0\le j<d$ use the conditional laws of the finer $U_{j+1}$ given the coarser $U_j$ in these two chains. The density chain rule gives exactly
$$
 H(\nu_0\mid\mu_0)+
 \sum_{j=0}^{d-1}\mathbb E_{\nu_j}
  H\big(\nu(U_{j+1}\mid U_j)\mid\mu(U_{j+1}\mid U_j)\big)
      =H(\nu\mid\mu)=o(Vg^2),                                       \tag{3}
$$
with the reversed statement under $\mu$. Indeed conditioning on all the preceding coarser levels adds no information given $U_j$, and the original coarsening transitions are identical, so the full path relative entropy equals its fine marginal relative entropy. Thus the summed nonnegative conditional changes over all visited blocks have the stated total budget.

For a concrete consequence, take any sequence of events on the visited gauge history and any speed $s_N\ge c Vg^2$ with $c>0$. For each $a>1$, Hölder gives $\nu(E)\le(\mathbb E_\mu L^a)^{1/a}\mu(E)^{1-1/a}$ and its reverse with the corresponding inverse moment. Equation (2), followed by $a\to\infty$, shows that the upper and lower logarithmic probability rates at speed $s_N$ agree under both laws, also for a rate $-\infty$. In particular a pure coarse-event volume rate transfers intact whenever its number of sites is at least $c Vg^2$. For a uniformly rescaled cubic block this includes the linear scale ratio $O(g^{-1/2})$. No assumed pure event about the supersymmetric mass or the represented running coupling enters this transfer.

At finitely many prescribed positive masses the exact same conclusions hold jointly by the fixed-mass bounds. Diagonalizing also over $m=1/k\downarrow0$, over integer moment orders and threshold precisions gives positive masses tending to zero for which (1)–(3) hold with $C(0)=\lim_{m\downarrow0}C(m)$. The bounds concern normalized vacuum densities and averaged conditional laws. C15 additionally requires the actual compact local interaction norms at all gauge values, inherited physical sources and the critical mass parameters.
