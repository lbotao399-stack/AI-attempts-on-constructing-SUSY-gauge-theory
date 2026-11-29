# A spectral window for the actual separated magnetic selfcorrelation

Write $V=N^3$, $\beta=4\log N/K_0$ for fixed $K_0>0$, and $|m|\le1/2592$. Use the original physical unmarked partition $Z_N=\operatorname{Tr}T^N$ and the complete ordered magnetic vertex $O_\alpha$ from [the original-spin calculation](ordered_magnetic_norm.md). For all sufficiently large admitted cutoffs there is $c>0$, independent of $N$ and $m$, such that at $t=N/3$ the actual separated magnetic selfcorrelation satisfies
$$
 \frac1{VZ_N}\sum_{\alpha\ {\rm spinor\ outputs}}
     \|T^{t/2}O_\alpha T^{(N-t)/2}\|_2^2
 \ge \frac c\beta\,N^{-10t}.                                               \tag{1}
$$
The proof also works for all $0\le t\le N$ in the spectral word. At separations covered by the original two-step dictionary that word is the magnetic selfcorrelation.

## Equal-time weight and approximation in its own norm

Let $D_0=Z_N^{-1}\sum_{\alpha}\|O_\alpha T^{N/2}\|_2^2$. The ordered norm identity bounds its integrand below by $2\sum_{i<k}\|F_{ik}\|^2/(7+m)$. To check the vacuum expectation, take the event $E$ where $\beta\|F_{12}\|^2\le bV$. In the potential-centered representation,
$$
 \frac{\|1_E T^{N/2}\|_2^2}{Z_N}
 \le\frac{C_T Z_{N-1}}{Z_N}\ C_T^{-1}\|1_ET1_E\|,\qquad
 C_T=e^{40V}\lambda_0^{3V}.                                                \tag{2}
$$
Apply the [one-link conditional small-disk bound and disjoint clover selection](../physical_current_floor.md) to the second factor. Since $M_g=(vF)^{1/2}$ is a multiplier of norm at most $e^{20V}$, the result is at most $2^{V/9}(C b)^{V/18}$ for $Cb<1$. Here $F=F_m^{\rm can}$ and $\lambda_0$ is the original one-link Wilson integral. The [physical partition bound](ordered_magnetic_norm.md) gives $C_TZ_{N-1}/Z_N\le e^{150V}\lambda_0^{-3(N+1)/(N-1)}$. Since $\log(1/\lambda_0)/V\to0$, choose fixed $b>0$ such that the right side of (2) is at most $e^{-V}$ eventually. Thus $D_0\ge c_0V/\beta$. The vacuum upper bound proved in the same source gives $D_0\le C_0 V/\beta$.

At each field let $h$ be the two annihilation coefficient rows and $A=h c$ the resulting two canonical operators. In $E_\alpha=M_g^{-1}O_\alpha M_g$, the two upper rows are the signed, permuted coefficients of $A^\dagger$ and the lower rows are $F^{-1}A F$. Keep the upper rows exactly and take $A/17$ in the two lower rows to obtain $\widetilde E_\alpha$. Put $\widetilde O_\alpha=M_g\widetilde E_\alpha M_g^{-1}$. Every comparison respects gauge covariance and preserves the physical sector.

Write $S$ for the full Gaussian conjugation matrix on annihilators followed by creators. The squared Euclidean coefficient norm of the difference of the lower rows after conjugation back by $M_g$ is the trace of
$$
 (h,0)(S^{-1}-I/17)S(S^{-1}-I/17)(h,0)^\dagger
 =h[B_m^{-1}-2I/17+(B_m+A_{\rm can}^\dagger B_m^{-T}A_{\rm can})/17^2]h^\dagger.
$$
The upper bound for the last parenthesis in the numerator is $(7+m)+9/(1+m)<17$ by the original $\|A_{\rm can}\|\le3$. Therefore this matrix is bounded by $h B_m^{-1}h^\dagger-hh^\dagger/17\le [1-(1+m)/17]hB_m^{-1}h^\dagger$. A linear CAR row has squared operator norm bounded by its squared coefficient norm. The exact four-output contact is $\operatorname{tr}(hB_m^{-1}h^\dagger)I$. Consequently, with $q=\sqrt{1-2591/(2592\cdot17)}<1$,
$$
 \sum_\alpha (O_\alpha-\widetilde O_\alpha)^\dagger (O_\alpha-\widetilde O_\alpha)
 \le q^2\sum_\alpha O_\alpha^\dagger O_\alpha.                           \tag{3}
$$
This is a relative estimate on every field, including zeros of the entire clover. It requires no approximation of the inverse Wilson matrix. The scaling $1/17$ occurs only in the auxiliary comparison operators.

## Entire inverse-transfer domain of the polynomial tests

Write $T=M_gKM_g$, $T_{\rm kin}=K^{1/2}vF K^{1/2}$, and let $U$ be the unitary polar factor of $K^{1/2}M_g=UT^{1/2}$. Thus $T^{1/2}=M_g K^{1/2}U$, $T_{\rm kin}=UTU^\dagger$. At fixed $N$, $M_g$ is boundedly invertible. The exact domain of $T^{-1/2}$ is $M_g\operatorname{Ran}K^{1/2}$. Consequently whenever $\widetilde E_\alpha K^{1/2}U\psi\in\operatorname{Ran}K^{1/2}$,
$$
 T^{-1/2}\widetilde O_\alpha T^{1/2}\psi
 =U^\dagger K^{-1/2}\widetilde E_\alpha K^{1/2}U\psi.                    \tag{4}
$$

Split each of these rows into its original four-leaf terms at each site and color. There are at most $C V$ terms, each with coefficient bounded by a numerical constant. A term is odd at just its canonical site and its entire bosonic coefficient depends only on the four distinct fundamental links of one leaf. Products and traces of fundamental matrix entries introduce only a fixed number of summands. Set $D=4$.

For a fixed term let $n_e$ be the incoming nonnegative integer twice the spin on link $e$. Write $\lambda_n=2e^{-\beta}I_{n+1}(\beta)/\beta$ for the one-link eigenvalue, and $H=\sum_{e\ {\rm spatial\ bonds}}\log(\lambda_0/\lambda_{n_e})\ge0$ for the diagonal kinetic cost. Split the full term into shifts from joint input labels $(n_e)$ to $(n_e+\Delta_e)$. Each fundamental factor changes a single link by at most one, so $\sum_e|\Delta_e|\le D$ and only the at most $D$ touched links can change. There are at most $(2D+1)^D$ offsets. For any fixed offset, distinct incoming blocks have orthogonal outgoing blocks. Each block norm is at most the original multiplier norm, uniformly in every representation multiplicity. Half-conjugation multiplies a block by $\prod_e(\lambda_{n_e}/\lambda_{n_e+\Delta_e})^{1/2}$.

The [actual Wilson recurrence, equations (5)–(7)](../../b08_complete_current_energy_20261128/integrated/sources/weighted_wilson_source_transport.md) gives
$$
 1<\lambda_j/\lambda_{j+1}
 =2(j+2)/\beta+I_{j+3}(\beta)/I_{j+2}(\beta)<1+2(j+2)/\beta .
$$
Each increasing step with $j\ge\lceil\beta\rceil$ costs at least a factor two. Therefore $n_e\le\lceil\beta\rceil+H/\log 2$. The squared ratio for a complete word is at most $[1+2(\max_e n_e+D+2)/\beta]^D\le C_D(1+H)^D$ at $\beta\ge1$. This bounds all offsets, also when several factors touch the same link. For a single term $R$ after kinetic half-conjugation, let $H_{\rm leaf}$ be the sum of the four link costs on its leaf. The proof above gives $\|R\xi\|^2\le C\langle\xi,(1+H_{\rm leaf})^4\xi\rangle$. The same proof with reciprocal ratios on the four links bounds $\|R^\dagger\xi\|^2$ identically: a downward shift takes the reciprocal of an upward adjacent ratio at its lower endpoint. Both orders and their adjoints are defined on finite Peter–Weyl sums there.

Half-conjugation cancels on every untouched link. For two such terms $R,R'$ with disjoint gauge supports and different canonical sites, their bosonic factors commute and their canonical operators anticommute with each other's adjoints. Thus $\{R,(R')^\dagger\}=0$. Each term has only a bounded number of neighbors sharing a gauge link or its canonical site. Use the norm upper bound by the complete anticommutator for the sum of odd terms. On every remaining neighbor pair apply Cauchy–Schwarz separately to the ordinary and adjoint norms. Since each edge belongs to a bounded number of terms, $\sum_{\rm terms}H_{\rm leaf}\le C H$ and $0\le H_{\rm leaf}\le H$. The kinetic costs commute, so $\sum_{\rm terms}(1+H_{\rm leaf})^4\le C(V+H^4)$. The resulting bound is
$$
 \|K^{-1/2}\widetilde E_\alpha K^{1/2}\xi\|^2
 \le C\langle\xi,(V+H^4)\xi\rangle.                                     \tag{5}
$$
Initially (5) holds on finite Peter–Weyl sums. These are a core for the diagonal weight on the right. Since $\widetilde E_\alpha$ is bounded at fixed $N$ and $K^{-1/2}$ is closed, approximation in the weighted graph norm proves the actual domain assertion and (5) for every vector on that domain.

The vacuum state in this representation is $T_{\rm kin}^N/Z_N$. From $T_{\rm kin}\le e^{40V}K$ obtain the form inequality $e^H=\lambda_0^{3V}K^{-1}\le C_T T_{\rm kin}^{-1}$, including the domain by regularization. Its vacuum expectation is at most $C_T Z_{N-1}/Z_N\le e^{C V}$ uniformly on the running family. For this spectral distribution $\Pr(H>q)\le\min(1,e^{CV-q})$. Integrating its polynomial tail starting at $CV$ gives $\mathbb E(1+H)^4\le C(1+V)^4$. Every individual populated eigenvector belongs to the weighted domain in (5), since the weighted sum of its nonnegative squared norms is finite and all transfer eigenvalues are positive. This justifies (4) in the entire subsequent thermal trace.

## Directed spectral tail and the original mark

Let $\lambda_r$ and $\lambda_s$ now be eigenvalues in the original physical transfer basis; the one-link quantities above were used only for (5). Squaring (4) against the complete vacuum columns and applying (5) yields
$$
 \frac1{Z_N}\sum_{\substack{\alpha,r,s\\\text{spin outputs and physical states}}}
 |(\widetilde O_\alpha)_{rs}|^2\lambda_s^N\frac{\lambda_s}{\lambda_r}
 \le C (1+V)^4.                                                        \tag{6}
$$
In the norm of these coefficient arrays with weight $\lambda_s^N/Z_N$, project onto $\lambda_s/\lambda_r>R$. The norm squared of the projected approximation is at most the right side of (6) divided by $R$. Choose $R=N^{10}$. Since $D_0\ge c_0 V/\beta$, the ratio of that upper bound to $D_0$ is at most $C\beta/N$, tending to zero. Eventually, uniformly in the mass cap, the norm of the projected approximation is at most $(1-q)\sqrt{D_0}/2$. On the same projection (3) bounds the norm of the difference by $q\sqrt{D_0}$. The projected original norm is therefore at most $(1+q)\sqrt{D_0}/2$. At least $[1-(1+q)^2/4]D_0>0$ of its squared weight remains in $\lambda_r/\lambda_s\ge N^{-10}$.

Finally the separated squared norm uses exactly the weight $\lambda_s^N(\lambda_r/\lambda_s)^t$, yielding (1). This last step needs adjoint symmetry only if one wishes to reflect the separation $t\mapsto N-t$; it requires no such symmetry of the approximation. The full current has an additional electric derivative and its interference with the magnetic mark; the present lower estimate concerns the magnetic selfcorrelation.

[Exact checks](check_magnetic_windows.py) cover the Gaussian comparison, the radial Casimir recurrence through the sixth power, and the four-link ratio inequality.
