# Conditional index fluctuations with the first physical Majorana block at zero mass

Issue #305, adjoint overlap C14/C15. Li Botao, operator. OpenAI Codex, calculation. Input main `4c5eca75db969d1e115854f00fcf1255184fb0fc`. On the thermal periods $N=32\cdot3^j$ and $V=N^4$, keep the [original width-three Gaussian kernel](uv20_exact_blocking.md). At zero external coarse Grassmann field its scalar density on the fine links is proportional to the original gauge density times $\operatorname{Pf}(CL_m)$, where $L_m=D_m+Q_3^*Q_3$, $D_m=m+(1-m)D$, and $Q_3$ is the original coisometric transport average. Write $\mathbb E$ for expectation in this normalized scalar measure. The physical kernel constant $3^{-6V/81}$ cancels from this expectation. The integer $\nu/4$ is the fine overlap index divided by four. Let $\mathcal D$ record the [unaltered links and fermion averaging matrices](fixed_block_data_charge_insertion.md) at the widths $L,3L,\ldots,3^j$ preserved by the fixed local insertion for a given $\epsilon>0$.

For every fixed $p>0$, uniformly for $0\le m\le1$ and $\beta/\log N$ in a fixed compact subinterval of $(0,\infty)$, at sufficiently large $N$,
$$
\mathbb E\operatorname{Var}(\nu/4\mid\mathcal D)
 \ge c_{\epsilon,p}\frac{V}{(1+\log V)^8}e^{-(2\pi^2+\epsilon)\beta},
$$
$$
\mathbb E\left|\mathbb E(e^{i\theta\nu/4}\mid\mathcal D)\right|
 \le \exp\!\left[-c_{\epsilon,p}\frac{V}{(1+\log V)^8}
       e^{-(2\pi^2+\epsilon)\beta}\sin^2(\theta/2)\right]
       +C_p V^{-p}+e^{-c_\epsilon V}.
$$

### The fermionic cost of one flip

On the full physical collar the [first-lift estimate](overlap334-gap-review.md) and its [independent verification](donor334-first-lift-review.md) give $\operatorname{Re}L_m\ge1/156$ and $\|L_m\|\le2$. The oriented Pfaffian is positive along the path to $m=1$. As $C$ is unitary in this basis and the dimension is $12V$,
$$
156^{-6V}\le\operatorname{Pf}(CL_m)\le2^{6V},\qquad
\log\operatorname{Pf}(CL_m)=\tfrac14\operatorname{Tr}\log(L_m^*L_m).
$$
Thus the gauge probability estimate for the complement of $\beta E\le AV$, with arbitrarily large exponential rate on increasing $A$, gives a complement of probability at most $e^{-cV}$ in the present measure. Both it and the shell are gauge invariant. The disjoint buffered cube construction and site-Haar argument in [the pure gauge proof](conditional_index_fluctuations.md) therefore still give at least $c_\epsilon V$ active cubes except on a set of probability at most $e^{-c_\epsilon V}$. Activity, the orbit, its canonical representative and the change of index are defined there independently of the density.

For a flip in one cube, the trace norm $\|D'-D\|_1$ is bounded by $C_\epsilon$, by the telescoped [November Wilson-sign expansion](local_charge_insertion.md) summed over all orders. Only finitely many width-three cells have a changed averaging path, so the difference of the two projections $Q_3^*Q_3$ has bounded rank and norm. Consequently $\|L'_m-L_m\|_1\le C_\epsilon$. Applying $|\det(1+X)|\le\exp(\|X\|_1)$ in both directions to $(L'_m-L_m)L_m^{-1}$ and its reverse bounds the absolute log Pfaffian ratio by $78\|L'_m-L_m\|_1$. This uses just the two endpoints, even when their indices differ. Including the original gauge plaquettes, the success-to-failure odds for flipping any one active cube conditional on all other cubes lie between $c_\epsilon e^{-(2\pi^2+\epsilon)\beta}$ and $C_\epsilon$.

### Local approximation of the extensive logarithm

Truncate the binomial series for the Wilson sign at order $l$ as in the local insertion proof. With $q=97/98$, the resulting $L_{m,l}$ differs from $L_m$ in operator norm by at most $Cq^l$ and consists of paths of length at most $\max(2l+1,16)$. The number 16 allows both increasing-coordinate paths in a width-three cell. This counts the actual gauge links determining each term, including those internal to $Q_3^*Q_3$. For sufficiently large $l$, the singular values of $L_{m,l}$ lie in $[1/312,3]$. The two positive squares differ in norm by at most $Cq^l$. The ordered eigenvalues differ by the same bound by min–max, so the traces of their logarithms differ by at most $C Vq^l$ by the scalar mean-value bound on $[312^{-2},9]$.

For $B=L_{m,l}^*L_{m,l}$, expand $\log B=(\log9)1-\sum_{n\ge1\ {\rm series}}(1-B/9)^n/n$. The contraction norm is at most $1-1/(9\cdot312^2)<1$. Truncation at degree $k$ costs at most $C V[1-1/(9\cdot312^2)]^k$ in the trace. Choose $l,k$ each bounded by $C_p(1+\log V)$ to make the sum of the errors in the quarter trace at most $V^{-p}$. The resulting real function of the links is a sum over closed paths of length at most $2k\max(2l+1,16)$. If an individual term is complex, take its real part; this leaves its set of contributing links unchanged. Signs from paths crossing the thermal seam remain those of the physical operator.

### Conditional distribution on the active cubes

On each full flip orbit, select greedily in a fixed lattice ordering a maximal subset of its active cubes whose changed links have pairwise lattice distance greater than the path length above, using the periodic lattice metric. Use the whole fixed support at each center in this test. The subset depends only on the orbit. Including the fixed buffer width, each selected center excludes at most $C_{\epsilon,p}(1+\log V)^8$ centers since the lattice has dimension four. On a typical orbit this leaves at least $c_{\epsilon,p}V/(1+\log V)^8$ selected cubes. Condition on the orbit and the states of all unselected active flips. Haar assigns equal weights to the remaining binary representatives. A term of the truncated trace can see at most one selected support. On the remaining binary states its value is therefore a constant plus a sum of single-flip functions after summing over all paths. The gauge weight already factorizes there.

Replacing the true Pfaffian log by the truncated one makes the selected flips independent Bernoulli variables, with each conditional odds between $e^{-2V^{-p}}c_\epsilon e^{-(2\pi^2+\epsilon)\beta}$ and $e^{2V^{-p}}C_\epsilon$. Indeed the true single-flip log odds are bounded at both endpoints with every other spin fixed. The normalized exact law on this conditional space has density between $e^{-2V^{-p}}$ and $e^{2V^{-p}}$ relative to the normalized product law. The index divided by four is a fixed number plus the number of selected successes. Its exact conditional variance, expressed as $\inf_{y\in\mathbb R}\mathbb E[(\nu/4-y)^2]$ on this space, is at least $e^{-2V^{-p}}$ times its product variance. The latter is the sum of the selected Bernoulli variances. For the characteristic function, the error in using the product is at most $e^{2V^{-p}}-1$. Each product factor has modulus $\sqrt{1-4u(1-u)\sin^2(\theta/2)}$ for success probability $u$. Apply total variance and the conditional triangle inequality down to $\mathcal D$, which is constant on the full orbit, and average over the exceptional orbits. This proves both inequalities.

If $\limsup\beta/\log N<2/\pi^2$, choose $\epsilon$ so that $(2\pi^2+\epsilon)\limsup\beta/\log N<4$. For each fixed modulus $q\ge2$, Fourier inversion gives convergence in mean absolute difference of each conditional residue probability to $1/q$. The one-loop slope $3/\pi^2$ lies outside this implication. The positive density used here is the first coarse Grassmann constant coefficient. The final fixed-rank source ratio in original massless vacuum units remains open.
