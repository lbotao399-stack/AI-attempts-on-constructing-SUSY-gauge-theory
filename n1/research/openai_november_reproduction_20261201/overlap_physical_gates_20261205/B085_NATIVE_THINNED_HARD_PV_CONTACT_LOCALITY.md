# Native hard PV contact locality on thinned temporal columns

This is an explicit supplier for the hard portion of the centered L¹ contact derivative. It is conditional on a product of actual link caps contained in one admitted collar, with verified quasi-local native contact W and its first two link derivatives as specified below. It does not discard or regularize the physical soft/source marks or prove admissible exterior abundance.

Let \(M=D+W+\epsilon\), and \(\mathcal H=\begin{pmatrix}0&M^\dagger\\M&0\end{pmatrix}\). Assume a uniform exponential Schur bound on \(\mathcal H\), and for selected true link i a bound \(\partial_i\mathcal H=J_i K_iJ_i\), \(\|K_i\|\le C\), where \(J_i(x)=e^{-\gamma d(x,e_i)}\); let \(\|\partial_i\partial_j\mathcal H\|_1\le C e^{-c d(e_i,e_j)}\) when \(i\ne j\). These bounds hold for the literal admitted gapped Wilson sign plus a genuinely finite-range local W with the corresponding support pattern: differentiate the uniform Wilson-sign contour resolvent, with local Wilson-link derivatives. A mixed term uses both endpoint pins in order and hence one exponentially decaying off-diagonal resolvent; the Wilson raw mixed derivative for distinct links vanishes. For a different W/source-dependent regulator its own hypotheses must be checked, not assumed from Wilson sign locality. Only the actual fixed admitted common cap paths are used.

Let \(B=M^\dagger M,\ R_\pm=(\mathcal H\mp i\tau)^{-1}\), \(q=\tau^2(B+\tau^2)^{-1}\), \(0<\tau\le1\). Standard weighted-resolvent argument here is elementary: for any 1-Lipschitz lattice function f, conjugating \(\mathcal H\) by \(e^{\alpha f}\) changes it in norm by at most \(C|\alpha|\), by the exponential Schur bound. For \(|\alpha|\le c\tau\) the resolvent identity and Neumann invert the perturbation, with weighted norm ≤\(2/\tau\). In particular \(\|J_iR_\pm J_j\|_1\le C\tau^{-1}e^{-c\tau d(e_i,e_j)}\): conjugate with \(f=d(\cdot,e_j)\), then factor Hilbert–Schmidt pin weights with uniformly bounded square sums in four dimensions; the same estimate in operator norm follows directly. Polynomial powers of the upper compression of \((\tau/2i)(R_+-R_-)\), which equals q, have weighted norm at most \(C^k\) at that same rate. Actual antiperiodic seam signs do not change exponential norms.

Consider the true confluent hard reference logarithm
\[
 \mathcal L_h = \tfrac14\mathrm{Tr}\big[\log(B+\tau^2)-\textstyle\sum_{a=1}^{k-1}q^a/a\big].
\]
At fixed exterior its mixed derivative for distinct i,j obeys
\[
 |\partial_i\partial_j\mathcal L_h|\le C_0^k (1+k^2)\tau^{-2}e^{-c\tau d(e_i,e_j)} .
\]
Indeed \(\det(\mathcal H-i\tau)=(-1)^{\dim M}\det(B+\tau^2)\); the trace Hessian is \(\mathrm{Tr}[R_+\partial_{ij}\mathcal H-R_+(\partial_j\mathcal H)R_+(\partial_i\mathcal H)]\). The first term uses localized mixed derivative in trace norm, the second crosses two separated pins. Differentiating q via the two resolvents gives first derivatives \(\tau\) times terms \(R_\pm(\partial_i\mathcal H)R_\pm\) and second derivatives \(\tau\) times the mixed single insertion and the two ordered double insertions. In any trace derivative of \(q^a\), the remaining q powers may be moved cyclically between resolvents but not through individual marks. If both differentiated links appear separately, at least one factor connecting their pins is a weighted product of resolvents and q powers and contributes \(e^{-c\tau d}\); the other factors have unweighted or same-weight bounds. Trace estimates use the pin square sums. The worst resolvent factors scale \(\tau^{-2}\), both for q's mixed second derivative and the product of two first derivatives. Product differentiation yields at most polynomially many positions in a; summing a≤k absorbs all remaining counts and weighted norm products in \(C_0^k(1+k^2)\). No approximation of the double or higher source contact has been made.

Fix actual anchor fillings on the common cap. Factor the product reference into the exact one-link hard restrictions at this anchor: subtract \(\mathcal L_h(g^{(i)};g^0)-\mathcal L_h(g^0)\) for each i, where only the i-th link is replaced. The derivative of the remaining hard log at i is the difference of its actual and one-active-link values, and telescoping coordinate paths bounds it by \(C\sum_{j\ne i}\sup|\partial_i\partial_j\mathcal L_h|\). For cyclic temporal spacing \(\ell\) between selected links, this is
\[
 \sup|\partial_i\log r_h|
 \le C C_0^k(1+k^2)\tau^{-2}
           \frac{e^{-c\tau\ell}}{1-e^{-c\tau\ell}} .
\]
Coordinate caps have uniformly bounded path length; under a smaller thermal radius the estimate can improve but is not needed. Thus at the running scale \(\tau\asymp\beta^{-1}\), \(k=O(\log\beta)\), spacing \(\ell=L\beta\log\beta\) gives \(O(\beta^{-A})\) for any fixed A by increasing L. This still permits \(O(N/(\beta\log\beta))\) temporal refresh links if genuine common admissible exteriors supply them.

This is a per-link hard residual derivative, not a global error estimate (summing over the entire column can erase the gain). In the exact derivative of the original signed density, it multiplies the already-present literal density without an inverse raw Pfaffian. The true low singular and same-law source/anchor contact derivatives are not small by this argument, nor does this supply signs, uniform convexity, or the actual full locality/source gate.
