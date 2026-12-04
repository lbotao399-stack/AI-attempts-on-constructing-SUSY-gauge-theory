# Native Ward signs with four coupled antipodal strips

Use the original \(N=36,m=-1/2,\beta=4\log36\) AP Wilson–Majorana regulator and complete six-component Ward stencil of WARD_NATIVE_FULL_EIGHT_LINK_CONDITIONAL. Keep its two active source pulses at \(t=0,11\) on the direction-one link based at spatial \(0\). Take an arbitrary direction-one link at each clock \(3,4,5,6,7,8\) and each spatial basepoint in
\[
 \{(18,18,0),(18,0,18),(0,18,18),(18,18,18)\}.
\]
This is one entire variable \(SU(2)^{26}\) fiber with all other links fixed flat. All six-link Wilson temporal couplings within each remote strip are retained; the distinct strips share no plaquettes with one another or the source pulses. The Haar–Wilson gauge factor alone separates across the strips; the original adjoint precision, oriented Pfaffian and sources **do not factor** across them.

## Complete support and finite-volume AP kernels

Each remote strip can change clovers only within clock support \(\{2,\ldots,9\}\); the pulse clock support is \(\{35,0,1,10,11,12\}\). No ordered native \(11,12,13\) clock pair with both entries in the union uses a remote clock. This is an exact sufficient support criterion even before checking spatial positions or taking the Ward spin combinations. With the two old pulse clocks held fixed, \(\{3,\ldots,8\}\) is the unique maximal-cardinality set of possible remote clocks under this criterion on the period 36 circle: prohibit differences \(\pm 11,\pm 12,\pm 13\), require each candidate's three-clock support avoids prohibited differences to active support, and enumerate all subsets of the resulting 14 candidates. The raw signed numerator is not approximated by imposing new gauge boundary conditions.

A selected free endpoint position is \((t,\ell+18h_1,18h_2,18h_3)\), \(\ell=0,1\), where \(h\) is its binary strip mask. The original AP kernel between two such sites uses the *same* native Fourier formula, multiplied termwise by \((-1)^{(h_1-h_1')n_1+(h_2-h_2')n_2+(h_3-h_3')n_3}\). This weight is even under each spatial momentum reflection. In particular the transverse odd sine sums remain zero, and the selected free inverse still repeats its real two-spin block. The longitudinal displacement \(\ell-\ell'\), odd \(\gamma_1\) term, and the even transverse clover terms are not dropped. The code reduces mask 4 to 2 and 5 to 3 only by exact symmetry of the \(n_2,n_3\) sums (only their cosine sum and the sum of squared sines occur). The AP oriented temporal Green function is unmodified.

## Aggregate comparison on the whole fiber

Treat every remote endpoint in a *single* exterior block \(E\), with \(T_E=G_{EE}\). Every hopping endpoint belongs to just one varied link, so \(\|V_E\|\le2\) and one real selected block has rank at most \(4\cdot24=96\) in its color-spin perturbation. Compare the complete \(T_E^T T_E\) with its signed row-sum bound; this includes all inter-strip free paths. The \(AE,EA\) spin crossing Frobenius bounds remain valid for the full aggregate, with the original \(\sqrt3\) color duplication only on each Frobenius leg. The determinant perturbation bound is thus the same trace-norm Schur estimate as in the eight-link reference, not a product of isolated remote determinants. In particular, the exterior-only sea \(p(E)=p(\mathrm{flat})\det(I+T_EV_E)\) uses *all* interactions between the variable strips. It is positive in the original orientation by the uniformly invertible interpolation \(I+sT_E V_E\), \(0\le s\le1\). The common exterior factor is divided only for a uniform analytic comparison and restored before averaging.

The exact active-field \(SU(2)^2\) mean is computed by the same positive 20-node baseline with all AP and mixed sources and its exact Wilson normalization. For each complete spin/source term use the corresponding original summed source-to-\(A\) and source-to-\(E\) row norms (including both small crossing legs and both original slots), exact bound on \(\mathbb E_A r_0r_{11}\), and add the errors with the actual Ward stencil coefficients. This gives a uniform six-component interval on the fully averaged \(A\)-mean for *every* remote orientation. The final ordered bilinear enclosure uses two independently chosen remote histories, not a quadratic average within one exterior. Thus the true conditional average over the entire coupled Wilson strip measure keeps the same signs after multiplying by the two respective positive original seas. This proof is conditional on the stipulated flat complement, and supplies neither its coverage under the native full-volume law, the full averaged heavy sign, nor the continuum score gate.


## Directed numerical enclosures

With \(10^{72}\)-scaled outward arithmetic, the aggregate exterior signed Gram gives \(\|T_E\|<0.354\); each \(AE,EA\) spin crossing Frobenius upper bound is \(9.781\times10^{-11}\). All six absolute sea-divided mean errors are below \(2.23\times10^{-27}\). In the original spin-oriented independent slots,
\[
 P/[p(E)p(E')]<-9.4932\times10^{-51},\qquad
 \widehat\delta/[p(E)p(E')]>1.0084\times10^{-50}.
\]
The polynomial determinant bound using \(\operatorname{rank}V_E\le96\) and \(\|T_EV_E\|<.708\) gives \(p(E)/p(\mathrm{flat})>.29^{96}\), since the nonunit eigenvalues have \(|\lambda-1|<.708\) and determinant orientation is positive. Thus the absolute two independent physical signs in common flat-sea units survive with the above margins multiplied by \(.29^{192}\). The attached replay includes the true AP Fourier sum, independent source sign and spin regressions, positive 20-node active mean, the full aggregate (not block diagonalized) signed Gram and Schur bounds, and the finite circle support check. No \(\beta\to\infty\) expansion is taken.
