# Absolute error from resolving or lifting the smallest fine singular values

Issue #305, task `overlap-adjoint-20261205`, adjoint overlap, C14/C18. Input main `0dc1e61d49774492b7f992d01f386402136871b4`. Li Botao, operator. OpenAI Codex, derivation. The [quadratic quartet calculation](terminal_paired_visibility.md) identifies which double pole survives the massless Pfaffian. The following bound applies directly to every signed physical word, including contacts and simultaneous saturation. It estimates an absolute error in units of the original massless vacuum.

At running inverse coupling $\beta$ on $V=N^4$ sites keep the original gauge factor $d\mu_\beta$, charge matrix $C$, massless overlap $D$ and $Z_0=\int\operatorname{Pf}(CD)d\mu_\beta$. Set $\tau=\exp(-V\beta^{-1/80})$. Compare each original fermion matrix with either of the following at the *same* fine links:
$$
 D\,\mathbf1_{(\tau,1]}(|D|),\qquad
 D_m=m+(1-m)D,\quad 0<m\le\tau .                                    \tag{1}
$$
The first sets an entire low singular subspace to zero. The second is the original positive-mass family. Keep the same orientation, thermal seam, physical rows and noise covariance at each block width. For any one of the three matrices $M$, write $I_k(M;U)$ for the undivided $k$-row word at links $U$, with terminal rows of norm at most one and the physical blocking contacts included. The empty word $I_0$ is its Pfaffian. The rows may depend measurably on $U$. For every sufficiently large cutoff and either choice $\widetilde D$ in (1),
$$
 \frac{1}{Z_0}\int
 \sup_{\substack{0\le k\le V\beta^{-1/80}/\log\beta\\
                   \mathrm{one\ block\ level,\ unit\ rows}}}
 |I_k(D;U)-I_k(\widetilde D;U)|\,d\mu_\beta(U)
 \le \exp[-3V\beta^{-1/80}/4].                                      \tag{2}
$$
The supremum ranges over all original aligned block levels, including the microscopic level. Bounded gauge spectators and restrictions to any measurable gauge event are allowed inside the integral. On the rounded field a word vanishes whenever the complex dimension of the entire singular subspace $[0,\tau]$ exceeds $k$. If that dimension is at most $k$, the word must saturate all of it. This preserves the possible contribution of a single visible quartet with four insertions. The rounded matrix obeys the same circle and chiral Hermiticity identities by spectral calculus. Its added nonzero-frequency quartets have equal numbers of the two chiralities, so the index is preserved. The spectral projection used for this comparison is a measurable finite-volume operator.

## Majorana complementary minors at a perturbed field

The November massive-QCD calculation expresses a saturated Grassmann integral as a complementary minor. For one Majorana field its absolute value for $l$ orthonormal inserted rows is bounded by the square root of the product of the largest $12V-l$ singular values of the action matrix. This follows by extending the rows to a unitary basis, taking the Pfaffian on the remaining coordinates, squaring and applying the singular-value compression inequality. Nonorthogonal unit rows multiply the bound by their exterior volume, at most one. [November restricted Gaussian construction, lines 45–74](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Minors.lean#L45-L74) · [Original signed Majorana minors and blocking contacts](ordered_source_minors.md)

Both choices have $\|\widetilde D-D\|\le\tau$ because $\|1-D\|\le1$. Both give skew action matrices after multiplication by $C$. For rounding, $|D|^2=(D+D^*)/2$ is charge compatible and commutes with $D$. Consider the segment $M_s=(1-s)D+s\widetilde D$, $0\le s\le1$. Each of its singular values in increasing order is at most the corresponding singular value $\sigma_i$ of $D$ plus $\tau$. Charge multiplication preserves these singular values. With the original pressure cutoff $\eta=\beta^{-1/30}$ and the capped product $p_\eta=\prod_{i\ {\rm fine\ modes}}\max(\sigma_i,\eta)^{1/2}$, any undivided integral of $l$ such rows therefore has modulus at most
$$
 \eta^{-l/2}\exp(6V\tau/\eta)\,p_\eta .
$$
Indeed each retained square-root factor grows by at most $(1+\tau/\eta)^{1/2}$ after capping, and each omitted capped factor costs at most $\eta^{-1/2}$. In differentiating the physical word in $s$, the derivative of the fine exponential inserts $\lambda^T C(\widetilde D-D)\lambda/2$. In the original ordered basis this is a sum over fewer than $(12V)^2$ pairs of distinct fine unit rows with coefficients of modulus at most $\tau$. Every term with a repeated insertion vanishes by alternation.

For a width $B=3^i$, a mean row carries the factor $B^{-1/2}Q_B$. A Gaussian contraction of an even subset of the noise rows has modulus at most one since its charge covariance has norm $(1-B^{-1})/2\le1$ and the rows have norm at most one. At most $2^k$ subsets occur. In each differentiated term the fine minor has at most $k+2$ rows. This gives the common pointwise estimates
$$
 \begin{aligned}
 |I_k(M_s;U)|&\le 2^k\eta^{-k/2}\exp(6V\tau/\eta)\,p_\eta,\\
 |\partial_s I_k(M_s;U)|&\le (12V)^2\tau\,
        2^k\eta^{-(k+2)/2}\exp(6V\tau/\eta)\,p_\eta .                \tag{3}
 \end{aligned}
$$
No inverse of $M_s$ is taken. In particular (3) permits a nontrivial exact kernel along the entire segment. The constants are independent of the block level. The gauges and rows are held fixed in differentiation, so any dependence of the rounding or rows on $U$ has no derivative cost.

## Comparison on the full gauge integral

The [relative pressure bounds, equations (1) and (4)](massless_relative_pressure.md), imply $\int p_\eta\,d\mu_\beta/Z_0\le\exp(CV\beta^{-1/40})$. On the action shell this follows from its fieldwise capped product bound divided by its lower massless pressure, and the complementary integral of the pure gauge weight is exponentially small in the same units. Integrate (3) in $s$ and use this single estimate. For $k\le V\beta^{-1/80}/\log\beta$, the contribution $(k/2)\log(1/\eta)$ is at most $V\beta^{-1/80}/60$. All other positive terms in the logarithm of the bound, including $k\log2$, divided by $V\beta^{-1/80}$ tend to zero. The term from $\tau$ is $-V\beta^{-1/80}$. This proves (2), also for the supremum inside the integral since its pointwise majorant is common. Measurability follows from the finite set of levels and degrees and compact row spheres with continuous multilinear tests at fixed links.

The two deformed vacuum densities are nonnegative. For the rounding this follows by continuing the rounded normal circle to unit positive mass, which preserves the real Majorana orientation on each field. By (2) at $k=0$, their integrals differ from $Z_0$ by at most $Z_0\exp[-3V\beta^{-1/80}/4]$. The first estimate of (3) and the same pressure bound give $\int\sup_k |I_k(\widetilde D;U)|d\mu_\beta/Z_0\le\exp[V\beta^{-1/80}/12]$ eventually for the stated rows. Dividing each word by its *own* vacuum and using these two estimates bounds the integrated absolute difference by $\exp[-V\beta^{-1/80}/2]$ for all sufficiently large $N$. This includes convergence in total variation of the actual gauge laws at masses zero and $m=\tau$.

In particular, on every block level with at most $V\beta^{-1/80}/\log\beta$ retained coordinates, the sum over **all coordinate words** of those normalized absolute errors is at most $\exp[-V\beta^{-1/80}/3]$ eventually. There are at most $2^{V\beta^{-1/80}/\log\beta}$ words in a coordinate basis. The bounds compare the full physical source functionals at the same cutoff. They leave open their size in the band between the exponentially small $\tau$ and the physical source strength $2/(b+1)$.

Signed by OpenAI Codex.
