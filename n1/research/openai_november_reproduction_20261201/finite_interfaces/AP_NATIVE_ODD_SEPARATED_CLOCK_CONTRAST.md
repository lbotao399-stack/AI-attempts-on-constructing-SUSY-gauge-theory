# Native odd gap-window certificate from two separated cofactor clocks

Input: private draft #268 at 29d2431c7e5909ba31eb06f3fc2e30813bb2f3bf. Keep the original AP circle, physical positive transfer where defined, original signed denominator \(Z_N\), and original Hermitian odd slice marks, e.g. the dressed packets in [the strict-strip window theorem](AP_NATIVE_ODD_TRANSITION_WINDOW.md). This test does not require a literal coincident-fermion measurement, Pfaffian division on any gauge field, or removing a thermal arc.

Let \(A_j\) be the original vacuum-normalized real symmetric Gram for a finite real family of those marks at separation \(j\), using polarization of the original self-read. As in the window theorem there is a positive semidefinite matrix measure \(dM\) on nonnegative transfer transition gaps, with
\[
 A_j=\int K_j(g)dM(g),\qquad K_j(g)=\frac{\cosh((N/2-j)g)}{\cosh(Ng/2)}.
\]
For strictly interior \(j\), \(K_j(+\infty)=0\). Set \(1\le j<j+h\le N/2\) with the required coherent insertions disjoint at both clocks. For \(G>0\) define \(k=K_{j+h}(G)/K_j(G)\in(0,1)\). Then the actual slow-window Gram obeys the following Loewner estimate:
\[
 M([0,G])\succeq M_j([0,G]):=\int_{[0,G]} K_j(g)\,dM(g)
 \succeq \frac{A_{j+h}-kA_j}{1-k}.
\tag{1}
\]
Indeed, \(\log(K_{j+h}/K_j)\) has derivative \((N/2-j-h)\tanh((N/2-j-h)g)-(N/2-j)\tanh((N/2-j)g)<0\) for \(g>0\), because \(x\tanh(xg)\) is strictly increasing on nonnegative \(x\). The normalized integrand of the right side is \(K_j(g)[(K_{j+h}/K_j)(g)-k]/(1-k)\), at most \(K_j\) inside the window and nonpositive outside. The infinity mass drops from both measured clocks. The coefficient of the positive band cannot be improved uniformly only by this inequality and these moments: the integrand is 1 at zero gap and 0 at the threshold, and a mixture at zero and just above the threshold asymptotically saturates the lower bound. The bound is not an assertion of population near the vacuum energy; the energies can be high while their **difference** is small.

For \(0<\ell<N\), let \(u=\min(\ell,N-\ell)\). Applying \(K_\ell(g)\ge e^{-uG}\) on \([0,G]\) gives a simultaneous lower bound for the original far-clock Gram:
\[
 A_\ell\succeq e^{-uG}\,\frac{A_{j+h}-k A_j}{1-k}.
\tag{2}
\]
For an exact rational threshold, choose \(r=1-a/N\), fixed positive rational \(a<N\), and \(G=-\log r\); then
\[
 k=\frac{r^{j+h}+r^{N-j-h}}{r^j+r^{N-j}}, \qquad e^{-uG}=r^u .
\]
Thus a certified lower eigenvalue \(d_N\) of the rationally normalized contrast on a chosen real source subspace yields the same dimension of positive directions at a macroscopic \(\ell\), with lower bound \(r^u d_N\). If \(d_N\ge cN^{-p}\) in the coefficient norm then field normalization \(N^{p/2}\) supplies an explicitly nonvanishing separated lower bound. One may instead compare the contrast to a strictly positive preexisting norm matrix on that subspace. Neither bound establishes joint continuum convergence, an interaction witness, nor locality of a profile outside the stipulated support class.

## Exact native measurement and strict-strip rejection

Take \(j\) and \(h\) as small as allowed by the coherent source supports, including fixed separated clocks; no macroscopic cofactor integrals enter the sufficient test. Each polarized raw entry \(\mathcal A_{j;ab}\) is the **undivided original degree-two marked Pfaffian** with the same temporal seam and spin conventions as the separated AP self-read. Integrate the contrasted raw polynomial \(\mathcal A_{j+h}-k\mathcal A_j\) under one original gauge weight, with same spatial path/heat coefficients at the two clocks; any nonpolynomial heat coefficients require separate validated approximation. Divide its gauge integral only by \((1-k)Z_N\). For a real coefficient Gram \(B\) and a threshold \(d\), the certificate is positivity of the integrated matrix \(\mathcal A_{j+h}-k\mathcal A_j-(1-k)d\,p(U)B\), in native orientation with \(Z_N>0\). Test its symmetric quadratic forms, not its entrywise signs. If \(h\) is fixed and \(j/N\) stays below \(1/2\) by a fixed margin, \(1-k\asymp_a h/N\); a numerical or analytic comparison must control its **absolute error at this canceled marked scale**. Using one native polynomial contrast avoids separately dividing raw conditional numbers, but does not automatically achieve that precision.

On any fixed strict strip, \(G=-\log(1-a/N)\ll1/\beta\) and the previous window theorem gives an absolute superpolynomial upper bound on \(M([0,G])\) on every normalized real profile family covered there. Hence (1) excludes any polynomial positive contrast in those directions, even if the two short reads are individually large. This is a native two-clock discriminator for a prospective critical history and a strict-strip negative control; the contrast has not been shown positive outside that strip.

[Exact rational clock replay](check_ap_native_odd_separated_clock_contrast.mjs).
