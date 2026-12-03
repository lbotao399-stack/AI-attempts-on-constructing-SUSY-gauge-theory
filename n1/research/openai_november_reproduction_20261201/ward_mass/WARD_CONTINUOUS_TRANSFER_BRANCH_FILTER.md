# A continuous filter for the original signed-gap branch Gram

The [cross-branch test](WARD_HEAVY_OPPOSITE_BRANCH_MARGINALS.md) already puts \(|\sinh E|\) on each transition. With transfer eigenvalues \(x,y\) and \(E=\log(x/y)\) (reverse the labels for the opposite convention), an original two-arc factor satisfies
\[
x^a y^b|\sinh E|\,1_{\sigma E>0}
=\tfrac12 x^{a-1}y^{b-1}[\sigma(x^2-y^2)]_+.
\]
The right side extends to zero transfer eigenvalues and preserves the native padding. In the donor's positive transfer representation take \(T\) normalized to be a contraction and keep that known scalar consistently across all traced powers, including the source and vacuum factors. For \(H=L_{T^2}-R_{T^2}\) on Hilbert–Schmidt operators, let \(B_Y=T^{(a-1)/2}Y T^{(b-1)/2}\) with the original ordered mark \(Y\). The unnormalized branch Gram is \(\tfrac12\langle B_Y,[\sigma H]_+B_Y\rangle\), with any extra prefactor the same as in the original Gram. All original grading/projection and AP factors are taken from that trace representation. The difference between the branches is just the centered first derivative in the two native clock orientations. Only the sum needs a new absolute-value filter; direct calculation of the unfiltered signed numerator is still an alternative.

For the degree-\(2d\) Chebyshev truncation \(p_d\) of \(|s|\), the exact series and a two-regime error are
\[
p_d(s)=\frac2\pi+\frac4\pi\sum_{k=1}^d\frac{(-1)^{k+1}T_{2k}(s)}{4k^2-1},\qquad
\big||s|-p_d(s)\big|\le
\min\left\{\frac{2}{\pi(2d+1)},\frac{4}{\pi(4(d+1)^2-1)|s|}\right\}.
\]
For the uniform bound telescope \(1/(4k^2-1)\); for the second, put \(s=\cos\theta\), sum the alternating complex geometric progression, and use Abel summation of its decreasing positive coefficients. Its partial sums have modulus at most \(1/|\cos\theta|\). At \(s=0\) use the first bound. The error for \(\tfrac12[\sigma H]_+\) has another factor \(1/4\) relative to this \(|s|\) error. For a split at \(|H|=\epsilon\), pay the first bound on the *source-weighted* shell norm and the second with \(|s|\ge\epsilon\) on the complement. Thus this arithmetic branch test does not impose a hard level spacing and gains beyond \(d^{-1}\) when native shell weight is small.

Every polynomial moment is a linear combination of integer-power native traces \(\operatorname{Tr}(Y^\dagger T^{a-1+2i}Y T^{b-1+2j})\), with the additional donor coefficients unchanged. At finite volume, a retained positive Peter–Weyl truncation gives \(\|T-T_J\|_1\le\|M_g\|^2\operatorname{Tr}(K-K_J)\) when \(T=M_g K M_g\) and the comparison stays on the same physical sector. For bounded \(Y\) and original and truncated contractions, a trace term changes by at most \((a+b-2+2i+2j)\|Y\|^2\|T-T_J\|_1\), by replacing single factors. For a mark with different insertion factors use the corresponding proven norm bounds rather than this bounded-\(Y\) version. The signed vacuum is normalized separately.

Verification: 500 exact rational coefficient-tail checks and 28,007 floating point grid checks of the two-regime envelope. No heavy physical branch trace evaluated.
