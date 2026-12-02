# Source-specific local bound in a native center sector

Let \(B\) be positive native transfer, \(a+b=N\), and let bounded marks \(M,L\) preserve the same electric center sector \(e\). Keep their placement and original unequal arcs. Define \(G_e(M)=\operatorname{Tr}_e(B^a M B^b M^\dagger)\ge0\). Hilbert--Schmidt Cauchy yields
\[
|\operatorname{Tr}_e(B^a M B^b L^\dagger)|\le\sqrt{G_e(M)G_e(L)}.
\]
In the spectral measure of \(B\), \(\lambda_i^a\lambda_j^b\le(a/N)\lambda_i^N+(b/N)\lambda_j^N\) by weighted AM--GM. Applying this with exact entries of \(M\) gives
\[
G_e(M)\le (a/N)\operatorname{Tr}_e(B^N MM^\dagger)
+(b/N)\operatorname{Tr}_e(B^N M^\dagger M).
\]
Thus the signed mixed trace can be bounded with local one-clock positive marks instead of global operator norm bounds. Swapping the cuts swaps the coefficients. The argument assumes the complete native insertion has exactly this two-mark realization; it does not discard contact sites to force one. In particular, comparison of these positive marked moments against the original current signal remains necessary.

For a real canonical magnetic mark \(M=\sum_i f_i(U)\gamma_i\) with commuting real gauge multipliers at one cut, \(\{\gamma_i,\gamma_j\}=2\delta_{ij}\) gives \(MM^\dagger=M^\dagger M=\sum_i f_i^2\). In the complex case, \(MM^\dagger+M^\dagger M=2\sum |f_i|^2\), giving a coefficient \(2\max(a,b)/N\) in the bound. For a local clover coefficient \(\sum_p L_p R_p b_p\), where \(U_p=a_p I+i b_p\cdot\sigma\) and \(R_p\) is orthogonal adjoint transport, weighted Cauchy and \(|b_p|^2\le2(1-a_p)\) bound the quadratic coefficient by \(2(\sum_p\|L_p\|)\sum_p\|L_p\|(1-a_p)\). Translation-invariant spatial sector averages of the defects are anisotropic plaquette-coupling derivatives of the original sector partition (with Wilson action shifted by its constant). This reduction does not replace ordered electric/derivative or cubic marks by scalar intensities or bound the native coupling derivative.
