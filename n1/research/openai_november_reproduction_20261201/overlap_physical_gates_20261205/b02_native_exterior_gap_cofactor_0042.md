# B02: the exterior metric keeps the true spectral-gap decay

Use the original full collar law with the physical \(m=c_*/N>0\), \(\beta=4\log N\), AP and both cuts. Let \(D=D_m\), \(G=D^{-1}\), \(s=\sigma_{\min}(D)\), \(Q\) the exterior projection with \(P=1-Q\), and \(W_\ell\) the exponential link halo centered \(\delta N\) away from \(Q\), with \(\delta>0\) fixed. The exact exterior metric is
\[
 R_Q=\Re(QGQ)=\frac{I_Q+m QG^\dagger GQ}{1+m}.
\]
The equality follows from the overlap circle. Normality of \(D_m\) implies \(\|R_Q^{-1/2}QG\|\le\sqrt{1+m}/\sqrt{m+s^2}\) by evaluating \(u/(1+mu)\) on the eigenvalues of \(QG^\dagger GQ\).

Let \(\rho\) be the lattice distance from \(\ell\), \(a=\kappa s\) with \(\kappa\) a sufficiently small constant, and \(f=e^{-a\rho}\). Uniform locality on the donor collar gives \(\|D_a-D\|\le C a\) for \(D_a=f^{-1}Df\). Therefore \(f^{-1}Gf=G H\), where \(H=[I+(D_a-D)G]^{-1}\) is bounded. Factor the exterior weight as \(Qf=e^{-a\delta N}Q\widetilde f\) with the bounded global \(a\)-Lipschitz multiplier \(\widetilde f=\min(1,e^{a(\delta N-\rho)})\). Its commutator obeys \(\|[D,\widetilde f]\|\le C a\). The order of the factors matters:
\[
 \widetilde f G = G(\widetilde f+[D,\widetilde f]G),\qquad
 R_Q^{-1/2} QG P W_\ell
 =e^{-a\delta N} R_Q^{-1/2}QG(\widetilde f+[D,\widetilde f]G)Hf^{-1}P W_\ell .
\]
Both factors next to \(G\) to its right are bounded; \(f^{-1}\) is absorbed by the original fixed-rate halo. Thus
\[
 \|R_Q^{-1/2} QG P W_\ell\|
 \le C\frac{e^{-c_\delta Ns}}{\sqrt{m+s^2}}.
\]
This multiplies the actual-gap decay by the genuine exterior-metric gain, instead of taking their minimum. The lattice distance and scalar multipliers preserve the AP spin frame; neither physical cut is moved.

If the smallest singular value belongs to a true quartet, write \(p_m=s^2p_{\setminus1}\), deleting one smallest quartet from the **absolute** Pfaffian magnitude. The bound gives
\[
 p_m\|R_Q^{-1/2} QG P W_\ell\|^4
 \le C p_{\setminus1}\,\frac{s^2 e^{-4c_\delta Ns}}{(m+s^2)^2}
 \le C' p_{\setminus1}
\]
at \(m=c_*/N\), since \(\sup_{z\ge0}z^2e^{-4c_\delta z}<\infty\). Nonreal overlap eigenvalues come in conjugate Kramers doublets, which give such a quartet. For a real kernel use its actual multiplicity; no universal real-zero quartet is assumed here. This is a per-history **raw** bound. The ordinary reflected-form estimate still needs control of the deleted-quartet weight relative to the native partition and participation of the original smooth source.

An exact test for that remaining exterior moment uses \(A=D^\dagger D\) and a nonnegative mark \(R=PRP\). With \(T=R_Q^{-1/2}QGP\), Woodbury gives
\[
 L := R-R^{1/2}D(A+mQ)^{-1}D^\dagger R^{1/2}
    = \frac{m}{1+m}R^{1/2}T^\dagger TR^{1/2},\qquad 0\le L\le R.
\]
On the same original history put \(F(\tau)=\det(I+\tau R)^{1/4}/\det(I+\tau(R-L))^{1/4}\) for \(\tau>0\). Integrating the log derivative on the segment \(R-L+uL\), \(0\le u\le1\), gives
\[
 \log F(\tau)\ge \frac{\tau\,\Tr L}{4(1+\tau\|R\|)}.
\]
This probes the original-law squared exterior trace with no annealed change of ensemble. Its second moment has not been bounded on that law. No RP or score conclusion follows.
