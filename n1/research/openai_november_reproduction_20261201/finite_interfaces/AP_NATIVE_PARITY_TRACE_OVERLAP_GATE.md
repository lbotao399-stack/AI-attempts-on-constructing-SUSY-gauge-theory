# Native parity trace gates for the odd AP gap and source overlap

Use the original positively oriented physical AP transfer \(T\), Gauss-projected Hilbert space, and grading \(\Pi=(-1)^F\) commuting with \(T\). Put \(P_s=(I+s\Pi)/2\), \(T_s=T|_{P_s\mathcal H}\), and \(A_s(j)=\operatorname{Tr}_{P_s\mathcal H}T_s^j\). All traces are on the original spatial volume and couplings, using actual powers of the same transfer. Assume stated positive powers are trace class. The final physical normalization is always \(Z_{\mathrm{AP}}(N)=A_+(N)+A_-(N)\). This supplies finite-cutoff sufficient criteria on the **same** mass as the accepted Ward conditions; none of the required native readings is asserted measured here.

## Top pair and gap from parity purities

Choose a positive integer \(j\le N/2\) with nonzero branch traces, and form
\[
 R_s=\frac{A_s(2j)}{A_s(j)^2},\qquad
 p_s=\frac{\lambda_s^j}{A_s(j)},\qquad \lambda_s=\|T_s\|.
\]
The sequence of branch normalized eigenweights at \(j\) sums to one, with maximum \(p_s\) and sum of squares \(R_s\). Consequently \(R_s\le p_s\le\sqrt{R_s}\). If \(R_s>1/2\), then \(p_s>1/2\), the top is simple, and \(R_s\le p_s^2+(1-p_s)^2\) improves the lower bound:
\[
 a_s:=\frac{1+\sqrt{2R_s-1}}2\le p_s\le b_s:=\sqrt{R_s}.
\]
In particular the ratio of the next positive eigenvalue to the top is no larger than \(((1-a_s)/a_s)^{1/j}\). Replace all quantities by outward bounds when only intervals are available. With both purities certified, the original top-pair absolute gap is enclosed by the interval for \(N\omega=N\log(\lambda_+/\lambda_-)\),
\[
 \frac Nj\log\frac{A_+(j)a_+}{A_-(j)b_-}
 \ \le N\omega\le\
 \frac Nj\log\frac{A_+(j)b_+}{A_-(j)a_-}.
\]
Thus at \(j\asymp N\) the needed \(1/N\) lattice-scale gap test is genuinely a finite relative trace test. One can instead compare the positive ratios before taking the log. An interval entirely outside \([-\ell,\ell]\) rules out the top pair for the intended band, but does not by itself exclude two almost equal *excited* modes.

For a longer integer power \(k\ge j\) define \(p_s(k)=\lambda_s^k/A_s(k)\). Since \(\sum_{i>0}(\lambda_{s,i}/\lambda_s)^j=(1-p_s)/p_s\), positivity and \(k/j\ge1\) give
\[
 p_s(k)\ge a_s(k):=\big[1+((1-a_s)/a_s)^{k/j}\big]^{-1}.
\]
In particular the top even AP thermal fraction is at least \(A_+(N)a_+(N)/Z_{\mathrm{AP}}(N)\). No external hypothesis of vacuum dominance or periodic positivity is used.

## Original mixed trace, tail removed by true one-sided source norms

Let \(O\) be the actual Hermitian odd physical source with its complete contact convention, denoted \(O_{+-}:P_-\mathcal H\to P_+\mathcal H\) on one block. Choose \(k,l\ge j\), e.g. \(k=t=N/3,l=N-t,j=N/3\) to use the original actual two-arc placement. For another use one may take \(k=\lfloor N/2\rfloor,l=N-k,j=k\), including odd periods. Define
\[
 \rho_+=T_+^k/A_+(k),\quad \rho_-=T_-^l/A_-(l),\quad
 B=\operatorname{Tr}(\rho_+ O_{+-}\rho_- O_{+-}^\dagger),\quad
 U_+=\operatorname{Tr}(\rho_+O_{+-}O_{+-}^\dagger),\quad
 U_-=\operatorname{Tr}(\rho_-O_{+-}^\dagger O_{+-}).
\]
The \(U_s\) require the actual contact-completed operator product, not a literal product of uncompleted coincident Grassmann symbols. They are true one-sided source norms, allowing some renormalized source families without bounding an operator norm. If \(z=\langle\psi_+,O\psi_-\rangle\) for the native top eigenstates, the spectral expansion is a sum of \(w_{+,i}w_{-,d}|O_{id}|^2\). The subset \(i>0\) costs at most \((1-a_+(k))U_-\), by the bound on every individual excited plus weight. The remaining non-top subset \(i=0,d>0\) costs at most \((1-a_-(l))U_+\). Thus with $\epsilon_+=1-a_+(k),\epsilon_-=1-a_-(l)$,
\[
 p_+(k)p_-(l)|z|^2\ge B-\epsilon_+U_--\epsilon_-U_+.
\]
A positive right side \(\delta\) proves \(|z|^2\ge\delta\) since the top weight product is at most one. Simultaneously certified gap in \([-\ell/N,\ell/N]\), this overlap, and actual top even thermal fraction \(p_*\) give
\[
 C_O(N/3)\ge p_*\delta(e^{-\ell/3}+e^{-2\ell/3})
\]
at the same Ward-admissible \(m_N\). No matching of unrelated masses or perturbative energy extrapolation.

Conversely, if the top pair is proved outside this band, its projected contribution to the band is exactly zero. The projected actual low-band \(C_O(t)\) is then bounded by \(A_+(t)A_-(N-t)[(1-a_+(t))U_-+(1-a_-(N-t))U_+]/Z_{\mathrm{AP}}(N)\), plus the corresponding expression with the two powers interchanged and the one-sided norms reevaluated. All terms are for the original two orientations. Thus only if this actual thermal tail bound is small does one rule out an appreciable band signal; the top-gap failure alone is not enough.

## Parity trace is not a positive periodic ensemble

For unmarked data, \(2A_s(j)=Z_{\mathrm{AP}}(j)+s Z_\Pi(j)\) with \(Z_\Pi(j)=\operatorname{Tr}(\Pi T^j)\), an auxiliary graded trace. The transfer-to-path-integral convention inserts the **periodic fermion temporal seam** for this graded trace, keeping the original gauge projection. This auxiliary trace need not have a positive path-integrand, and neither its value nor the periodic ensemble is a replacement for any physical AP normalization. Equivalently measure the grading operator directly on the AP transfer. In the marked trace put \(P_+\) at the chosen starting boundary and retain the order \(T^k O T^l O^\dagger\). The \(\Pi\)-term is the graded trace with that placement; moving it across one odd insertion changes its sign and exchanges the branch. This fixed placement is necessary for using \(B,U_s\) together. All spectral inequalities above use the positive projected **operators**, not individual unintegrated Pfaffians.
