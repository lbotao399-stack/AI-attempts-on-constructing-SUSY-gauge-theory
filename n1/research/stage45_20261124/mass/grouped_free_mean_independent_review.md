# Independent review: grouped complete free Majorana mean

**24 November 2026. Reviewer: GPT-6 Astra Pro, mass/extraction agent,
separate from the coordinating proof author. Human operator: Li Botao.
[Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

Reviewed [grouped_free_mean.md](../grouped_free_mean.md) against the
pinned actual repeated free family and complete normalized source
kernel. The theorem is accepted at its stated free, zero-mass scope.
It proves a fixed canonical fermion radius for one fixed grouping;
it proves no interacting input membership or physical critical-source
normalization.

## Exact identities and constants checked

- The composed kernel has covariance \((1-L^{-1})C^{-1}/2\), fine
  quadratic lift \(2Q_L^\dagger Q_L/(L-1)\), and fine mean
  \(2\sqrt L(D_b+2Q_L^\dagger Q_L/(L-1))^{-1}Q_L^\dagger/(L-1)\).
  The scalar kernel multiplier is \(c_L^{6V_c}\): its complete
  Berezin integral is exactly one. No physical inverse is used at a
  zero mode.
- The ordered-path edge count in a full cell is
  \(2L^3(s+1)(L-s-1)\le L^5/2\). With the variance factor
  \(1/(2L^4)\) and path length \(4(L-1)\), it gives exactly
  \(L(L-1)\) in the full cell inequality. The resulting complete
  conditional inverse bound is \(27\pi^2L(L-1)/4\).
- The within-cell Fourier normalization is \(L^{-5/2}\), including
  the physical fermion dilation. Every alias and all twelve spin/color
  entries are retained. For the positive alias majorant the exact
  integral is \(8(27+54+72+48)=1608\), and the nonzero-alias
  coefficient is \(8232960L\) before the prefactor.
- The physical-pole cancellation multiplies in the correct matrix
  order. Writing the complete regular part as \(E_b\), the product
  contains \(E_bD_{bL}+Lw_b(w_{bL}+E_{bL}A_{bL})^{-1}\).
  This is holomorphic through every zero of \(A_{bL}\); it is not an
  inverse on a selected physical subspace.
- The Fourier tube and the positive cover majorant justify
  periodization with all thermal signs and flat unitary twists.
  The row estimate is a canonical scalar-entry bound, not an
  operator-norm contraction on arbitrary Hilbert rows.
- At \(L=3^{64}\), the stated elementary comparisons give
  \(12\,2^{23}L^{-3/2}S_0(e^{-\sigma/2})<3/128<1/32\).
  With the source budget in equation (26), the full external shift
  costs at most one half. The input/output radius in (27) then gives
  exactly \(h/32+\sqrt{27\pi^2L(L-1)/4}+1/2=17h/32<h\).
- The source sign, complete covariance, scalar Pfaffian, retained
  quadratic and central two-source contact in equation (29) agree
  with the original left-source convention. Arbitrary interaction
  degree is retained in its full Gaussian expectation.

## Scope retained in this acceptance

The proof gains a small mean row by using the exact free covariance
identity before estimating. It does not give a corresponding column
contraction or erase the support/root costs of a cell with \(L^4\)
fine sites. A connected interacting logarithm still requires its own
smallness and support bounds. The theorem explicitly states these
limits. Its free radius therefore cannot be substituted into C14,
C15, or B08 as an interacting theorem. No milestone credit is awarded
by this review.
