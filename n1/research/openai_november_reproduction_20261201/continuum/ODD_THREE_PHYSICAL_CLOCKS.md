# A three-clock certificate for an odd physical gap band

The [native two-clock comparison](ODD_TWO_PHYSICAL_CLOCKS.md) forces weight at rescaled transfer gaps \(N|E|=O(1)\), but includes zero gaps. An additional earlier clock and a strict decrease between the later readings isolate a band bounded away from zero. Use the **same** bounded canonical odd Hermitian marks and physical Gauss transfer for all readings.

For \(0<d_0<d_1<d_2\le N/2\), write \(A_i=N/2-d_i\), \(h=|\log(\lambda_e/\lambda_o)|\). The paired AP kernel has clock dependence \(\cosh(A_i h)\) times a common positive factor. For \(0<a<b\) put
\[
L(a)=\frac{\cosh(A_1a)}{\cosh(A_2a)},\qquad
U(b)=\frac{\cosh(A_1b)}{\cosh(A_0b)}.
\]
Then the \(d_1\) band Gram satisfies
\[
H_{d_1}^{[a,b]}\succeq H_{d_1}-L(a)H_{d_2}-U(b)H_{d_0}.
\]
Indeed \(\cosh(Ah)/\cosh(Bh)\) increases for \(A\ge B\ge0\), as its log derivative is \(A\tanh(Ah)-B\tanh(Bh)\). Below \(a\) the first subtraction alone dominates the \(d_1\) kernel; above \(b\) the second does. Inside the band the kernel is at most the \(d_1\) kernel. Apply this to each positive transition Gram, including exactly degenerate pairs (which make no positive contribution to the certificate).

Suppose on one actual trajectory \(d_i/N\to s_i\) for three distinct positive time fractions up to \(1/2\). On a fixed finite-dimensional, possibly renormalized probe subspace assume \(H_{d_1}-H_{d_2}\succeq\delta I\) and \(H_{d_0},H_{d_2}\preceq MI\) for positive \(\delta,M\) independent of \(N\). Setting \(a=\alpha/N,\ b=B/N\), use \(L(a)\le\exp((A_1^2-A_2^2)a^2/2)\) and \(U(b)\le2 e^{-(d_1-d_0)b}\). Fixed sufficiently small \(\alpha>0\) and sufficiently large finite \(B\) give band Gram at least \(\delta I/2\) for large \(N\). This tests actual finite nonzero rescaled transition gaps, not a particle mass relative to a known vacuum. For interval data it suffices to use a lower bound on \(H_{d_1}\) and upper bounds on the other two Grams.

Both parity fractions obey the necessary lower bound furnished by this band: the upper-band estimate in the two-clock comparison can use \(\min(p_+,p_-)\) in place of \(p_-\), by comparing the same paired kernel to either even or odd Boltzmann weight separately and applying the bounded operator row sum in the opposite sector. With polynomial probe norms the band lower margin forces both thermal parity fractions to be at least inverse polynomial. In particular a fixed compatible strict-subpole strip cannot supply it. This does not give the interacting three readings or locate the critical history.

Checked pairwise in 159,720 exact integer eigenvalue-ratio cases, independently of the initial derivation.
