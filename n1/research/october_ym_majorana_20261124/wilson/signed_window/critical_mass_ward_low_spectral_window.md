# A scalar spectral test for a propagating signed Ward mass

Use the original thermal Wilson gauge integral at a real bare mass $m$ tending to zero, and write $P_m$ for its oriented Majorana Pfaffian, $Z_m$ for its positive signed partition and $Z_{\rm abs}$ for the integral of $|P_m|$. Let $H_m=\gamma_5D_m$ be the Hermitian Wilson matrix. For any original two-gluino coefficient between supports at lattice distance $d\ge2$, write $M_N$ for the sum of the products of the two row norms times the absolute spectator bounds, including the original finite space and spin sums. Fix $0<\Lambda<B$, where $B=9$ bounds $\|H_m\|$ at sufficiently small $|m|$. The signed coefficient has an approximation involving only the spectral subspace $|H_m|\le\Lambda$ and the original undivided two-row tensor. Its absolute error is at most

$$
 \frac{2 M_N}{\Lambda}\frac{Z_{\rm abs}}{Z_m}
                 \exp[-2\lfloor d/2\rfloor\Lambda/B].                \tag{1}
$$

In particular suppose at a candidate physical Ward mass that one actual separated column obeys $|C_N|\ge cN^{-p}$, $M_N\le C N^r$, $d\ge\tau N$ for some fixed $\tau>0$, and $Z_{\rm abs}/Z_m\le N^s$. For any fixed $A>B(p+r+s+1)/\tau$, its signed low-subspace approximation at $\Lambda=A\log N/N$ differs by $o(N^{-p})$. The original positive scalar first complementary weight on this same spectral event must obey

$$
 \frac{1}{Z_m}\int e^{-\beta E(U)}F_1(m;U)
     \mathbf1_{\{s_{\min}(D_m)\le A\log N/N\}}\,dU
              \ge (c/C-o(1))N^{-p-r} .                              \tag{2}
$$

This includes the mass column at time $N/3$ in the original Ward fit. The filter can be applied to each of the six original amplitudes with the same cutoff and error bound after taking their maximum row normalization and minimum separation. No probability law for Wilson eigenvectors or positivity of their signed correlations is used. The low-subspace approximation keeps their actual source overlaps.

**Finite propagation.** With $k=\lfloor d/2\rfloor$ let $T_k$ be the Chebyshev polynomial specified by $T_k(\cos v)=\cos(kv)$. The even polynomial

$$
 p(x)=\frac{T_k((B^2+\Lambda^2-2x^2)/(B^2-\Lambda^2))}
             {T_k((B^2+\Lambda^2)/(B^2-\Lambda^2))}
$$

satisfies $p(0)=1$, $|p(x)|\le1$ for $|x|\le\Lambda$, and $|p(x)|\le 2e^{-2k\Lambda/B}$ for $\Lambda\le|x|\le B$. Indeed $T_k(\cosh v)=\cosh(kv)$ and the denominator has $v=\log[(B+\Lambda)/(B-\Lambda)]\ge2\Lambda/B$. Since $(1-p(x))/x$ is polynomial of degree $2k-1<d$, its matrix value on $H_m$ vanishes between the two supports by the original nearest-neighbor hopping rule. Local charge and chirality factors can be absorbed into the rows without changing this distance or their norms.

Use the polynomial continuation of $P_m H_m^{-1}$ supplied by the original two-row Majorana cofactors, with the local charge and chirality factors undone. Its operator norm is $F_1$, the product of all but the smallest paired singular amplitude. Between the separated supports this undivided operator is exactly its product with $p(H_m)$, since their difference is the indicated finite-range polynomial in $H_m$ times $P_m$. This identity extends to original Pfaffian zeros by continuity. There the range of the cofactor lies in the exact kernel, by multiplying the continued identity $H_m(P_mH_m^{-1})=P_m I$. For the approximation retain $p(H_m)\mathbf1_{[0,\Lambda]}(|H_m|)$ times the same cofactor. The high complementary term has pointwise norm at most $2|P_m| e^{-2k\Lambda/B}/\Lambda$, including zero on kernel fibers. The low term has norm at most $F_1\mathbf1_{\{s_{\min}\le\Lambda\}}$. Testing the original rows, summing all terms with the prescribed signs and dividing by $Z_m$ proves (1) and (2).

**Beyond polynomial average sign.** Let $S_N=\log(Z_{\rm abs}/Z_m)\ge0$. If $S_N=o(N)$, (1) still resolves the signed column up to $o(N^{-p})$ with $\Lambda=A(\log N+S_N)/N$ and $A>B\max(1,p+r+1)/\tau$. If the average sign is uncontrolled, (1) gives the exact tradeoff between that sign, the spectral resolution, and propagation. Neither a strict subpole gap nor the sign of $\partial_0^c c_2$ alone establishes oppositely signed Ward numerators at two negative masses. The existence of a mass carrying the lower bound in (2) with the necessary two-column signed overlaps remains open.
