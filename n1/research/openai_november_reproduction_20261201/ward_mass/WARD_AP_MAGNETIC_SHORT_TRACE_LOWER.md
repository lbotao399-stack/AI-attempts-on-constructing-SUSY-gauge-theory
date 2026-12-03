# A short-trace lower bound for the native AP magnetic gap Gram

Keep the original positive contraction \(T\) and a Hermitian magnetic readout \(M\) as in the [native noncommutation result](WARD_FINITE_MAGNETIC_COMMUTATOR_NONZERO.md). Pad it to \(J=TMT\) when comparing two-step slabs. Write \(B=[T^2,J]\), \(C_0=\|B\|_{\rm HS}^2>0\), and for integer \(k\ge1\) use
\[
 C_k=\|T^{k/2} B T^{k/2}\|_{\rm HS}^2.
\]
Every \(C_k\) is a four-term trace at integer powers with the same \(J\): for real Hermitian \(J\) in the operator sense,
\[
 C_k=\mathrm{Tr}(J^\dagger T^{k+4}JT^k)+\mathrm{Tr}(J^\dagger T^kJT^{k+4})
 -2\mathrm{Re}\mathrm{Tr}(J^\dagger T^{k+2}JT^{k+2}).
\]
No spectral cutoff or additional polarizing mark is introduced. The thermal-vacuum and spatial prefactors in the original trace convention must still be included.

Indeed the sum of the [two branch Grams](WARD_CONTINUOUS_TRANSFER_BRANCH_FILTER.md), before the common \(1/(N^3Z_N)\) factor, is
\[
 G=\frac12\sum_{r,s}|J_{rs}|^2\,|\lambda_r^2-\lambda_s^2|\,\lambda_r^{a-1}\lambda_s^{b-1},
\]
with the two original positive arc powers \(a,b\). Since \(0\le\lambda\le1\), replacing the absolute difference by its square gives a lower bound. The remaining weight \(|B_{rs}|^2\) is symmetric under reversal. Averaging the two orders and applying AM–GM replaces the unequal arc powers by \((\lambda_r\lambda_s)^{\nu}\), where \(\nu=(a+b-2)/2\). Jensen in this weighted probability gives, for \(1\le k\le\nu\),
\[
 G\ \ge\ \tfrac12 C_0 (C_k/C_0)^{\nu/k}.
\]
These moments are strictly positive because \(T\) is injective and \(B\ne0\). The bound improves with increasing \(k\) by monotonicity of positive moment norms, at the price of longer traces. A second short-trace bound uses \(C_{\rm unpadded}=\|[T^2,M]\|_{\rm HS}^2\): within the same weighted probability \(\mathbb E[(\lambda_r\lambda_s)^{-2}]=C_{\rm unpadded}/C_0\), which gives \(G\ge(C_0/2)(C_0/C_{\rm unpadded})^{\nu/2}\). The \(k=1\) bound is at least as strong when that weighted trace is available.

Exact checks: 780 symmetric finite spectral fixtures verified the first-moment inequality for integer \(\nu\) using unscaled integer eigenvalues after removing the common homogeneous factor. Analytically the contraction is needed for the absolute-to-square comparison and AM–GM/Jensen cover positive and half-integer arc exponents. This is an unpolarized bound; coherent reversal exchanges the spin orientations, so fixed signed spin projections cannot use its symmetry without a separate identity. No lower bound at the required original current scale, and no sign of the Ward contrast, has been computed.
