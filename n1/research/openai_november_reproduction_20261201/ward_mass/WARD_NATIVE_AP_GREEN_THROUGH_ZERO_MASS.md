# Native AP Fourier Green form through zero bare mass

This is a kernel identity for the original heavy-to-light native four-link scanner, not a change in mass convention or an interacting mass claim. At a spatial free Wilson momentum write \(w=4+m-\sum_i\cos p_i\), \(W=1+w^2+\sum_i\sin^2p_i\). In the comparison range \(w>0\). The scalar AP free denominator is \(W-2w\cos p_0\), with \(p_0=(2j+1)\pi/N\). Let \(z=\sqrt{(W-2w)(W+2w)}\), \(r=2w/(W+z)\le1\), where \(W-2w=(w-1)^2+\sum_i\sin^2 p_i\ge0\).

For \(0\le k<N\) the original Green kernel away from \(z=0\) is
\[
 H(k)=\frac{r^k-r^{N-k}}{z(1+r^N)},\qquad H(k+N)=-H(k).
\]
Use the exact cancellation
\[
 \frac{1-r}{z}=\frac{1+z/(W+2w)}{W+z}
\]
(which follows from \(z^2=(W-2w)(W+2w)\)) and replace \((r^k-r^{N-k})/(1-r)\) by the signed finite sum \(\sum_{j=k}^{N-k-1}r^j\), reversing the sign and bounds when \(k>N-k\). This implements \(H\) without a division by \(z\) or \(1-r\), including at the free zero spatial momentum and zero bare mass. There \(W=2,w=1,r=1\) and the exact kernel is \(H(k)=(N-2k)/4\) through the same AP seam. The scalar inverse verifies \(W H(k)-w(H(k+1)+H(k-1))=\delta_{k0}\) on the AP fundamental domain. At all \(w>0\), \(W\ge2w\), this operator is strictly positive at fixed AP \(N\) since \(\cos p_0<1\). A separate singularity obstruction for the interacting finite-rank chart must still be checked or avoided by a bordered polynomial.

With this formula neither a zero-mass snapshot nor a common-mass interval near zero requires favoring one real branch of \(z\) by hand. Use directed arithmetic on the nonnegative identity for the radical. The spin-color numerator (and both AP orientations and markings) is unchanged. A finite-sum prefix implementation can reuse powers across all AP separations. For small intervals with \(\sqrt{(w-1)^2+\cdots}\) nonsmooth as a real formula, the *operator inverse* is smooth where invertible; derivative certification still requires the differentiated true inverse or independent error bounds, not differentiation of a one-sided square root at zero.

The independent residue verifier checks the AP inverse identity, AP seam and equality with the nonzero-\(z\) formula on 135,972 exact comparisons at cutoffs through 48, including 2,592 checks at \(z=0\). This specific verification tests true spatial zero-mode kernels \(W=1+w^2\); the algebraic formula and AP inverse uniqueness above cover all spatial momenta. No ensemble or score claim.
