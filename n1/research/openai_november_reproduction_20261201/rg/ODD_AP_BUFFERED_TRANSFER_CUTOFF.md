# Buffered physical energy cutoff for the odd AP clock

Use the exact positive Gibbs transition sampling of the complete odd mark \(O\), Hermitian with \(\|O\|\le1\). Sample \(i\) with probability \(e^{-NE_i}/Z_N\); transition to \(j\) with rate \(|O_{ji}|^2\) and put unused probability at zero payoff. Weight the transition by the complete AP kernel \(K_N(t,|E_i-E_j|)\). Let \(P=1_{H\le E_c}\), \(P_0=1_{H\le E_0}\), \(E_c>E_0\), and restrict the numerator to both \(i,j\) in \(P\), with the original \(Z_N\) throughout. For \(t\le N/2\) the omitted weight is nonnegative, and
\[
H(t)-H_P(t)\le\pi_N(E>E_0)+2e^{-t(E_c-E_0)}L_N,\quad
L_N=Z_N^{-1}\operatorname{Tr}(e^{-NH}P_0O(I-P)OP_0)\le1.
\]
Indeed initial rows beyond \(E_0\) cost their Gibbs mass, while all omitted transition partners from lower rows have gap at least \(E_c-E_0\). If there is a true earlier native clock upper \(H(r)\), \(r<t\le N/2\), the second term can instead be bounded by \(4e^{-(t-r)(E_c-E_0)}H(r)\), by comparing the two AP kernels on these same transitions.

For the three-clock annulus target at \(R\asymp N/\log N\), a true thermal tail \(o(R^{-p})\) and a buffer \((p+\epsilon)\log R/R\) suffice; no full discarded short-arc partition trace is needed. If \(H(R/2)=O(R^{-p})\) is certified, any fixed relative error can instead be addressed with a large constant times \(R^{-1}\) buffer. For \(0<u<N\), \(\pi_N(E>E_0)\le e^{-(N-u)E_0}Z_u/Z_N\) with energy zero at the maximal transfer eigenvalue. For example a proved polynomial \(Z_{N/2}/Z_N\) ratio would allow \(E_0=O(\log N/N)\), and a buffer cutoff \(O(\log^2N/N)\) without the earlier marked bound. No native thermal tail or relevant transition data are asserted.
