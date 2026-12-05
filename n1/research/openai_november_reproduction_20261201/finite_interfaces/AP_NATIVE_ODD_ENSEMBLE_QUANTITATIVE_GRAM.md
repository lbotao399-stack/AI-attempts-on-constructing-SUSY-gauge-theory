# A quantitative full native AP odd Gram from the actual plaquette dressings

Fix the original positive-slice Wilson–Majorana transfer on the physical Gauss subspace. Use the scalar plaquette \(F=2+\frac12\operatorname{ReTr}U_p\) on four distinct spatial bonds and the coherent canonical supported pure-bar cubic and its full reflected adjoint from AP_NATIVE_ENSEMBLE_GAP_WINDOW_JET_COERCIVITY. At a single strictly interior positive slice take the \(q\) actual words with gauge dressings \(U_j(F-2)\), \(0\le j<q\), where \(U_j\) denotes the Chebyshev polynomial of the second kind. These are finite linear combinations of the previously used actual dressings. The odd Gram below is for the **full interacting AP integral**, not a mixture of reflected fixed exteriors. It concerns distinct gauge dressings at one time, not clock translates of the same canonical odd word.

Use the original factorization \(T=A^{1/2}KA^{1/2}\) on the Gauss sector, with bounded strictly positive slice dressing \(A\) at this finite regulator and \(K\) the full product Wilson convolution tensor the identity on the finite Fock space. Write \(a_+=\|A\|\), \(a_-=\|A^{-1}\|^{-1}\), \(r=a_-/a_+\), \(A'=A/a_+\), \(S=T/\|T\|\), and \(\mathcal Z=\operatorname{Tr}_{\rm phys}S^{N_t}\). Use the same transfer normalization as the complete coherent reflected Gram. Denote the powers of \(S\) from the positive slice to the two ends of its half by \(\ell,s>0\); a prescribed source half-step is included in those powers, with the exact full reversal on the other half. No commutation of either heat factor with the marked word is assumed.

Let \(L_b\) be the number of spatial links, \(\lambda_j>0\) the native single-link spin-\(j\) multiplier of \(K\), and
\[
 k_q=\min_{\substack{j=0,1/2,\ldots\\ j\le(q-1)/2}}(\lambda_j/\lambda_0)^4,\qquad
 c_q=\Big(\sum_{j=1}^q j^2\Big)^{1/2},\qquad
 \eta=\frac{k_q r^2}{4c_q}.
\]
All are strictly positive at finite \(\beta>0\). Let \(b=\|C^\dagger\xi\|=\|C^\dagger\|>0\) for the canonical product of three distinct local color creators acting on the constant link function times a normalized gauge-singlet Fock vacuum \(\xi\); any fixed antisymmetric coefficient is retained in \(b\). The original normalized reflected Gram for these \(q\) words satisfies
\[
 \boxed{\lambda_{\min}(G_q)\ \ge\
 \frac{b^2 r^2}{4\mathcal Z}\,\eta^{\,2(\ell+s)}>0.}
\]
The cutoff constants are explicit and generally very small. This is not a lower bound at the renormalized continuum normalization.

## A finite kinetic inverse, not a compensating heat inverse on coordinates

For a complex coefficient vector \(c\), set \(P(x)=\sum_{j=0}^{q-1}c_jU_j(x)\), \(u=\xi\), and \(v=P(F-2)C^\dagger u\). On product Haar the plaquette product is Haar (integrate one of its four distinct bonds first), so \(F-2\) has the semicircle probability law \(2\sqrt{1-x^2}\,dx/\pi\). The Chebyshev identity \(U_j(\cos\theta)=\sin((j+1)\theta)/\sin\theta\) thus gives \(\|v\|=b\|c\|_2\), while \(\|P\|_\infty\le c_q\|c\|_2\). The vector \(v\) lies in the exact finite Peter–Weyl band with \(j\le(q-1)/2\) at each plaquette link, and spin zero elsewhere: each factor of \(F-2\) contributes only one fundamental at each of those links, with inverse orientations in the dual representation. Both \(u,v\) are gauge invariant. On their span \(K^{-1}\) is defined and has norm at most \(\lambda_0^{-L_b}k_q^{-1}\). No such inverse is taken on unrestricted vectors.

Put \(X=A'^{1/2}u,\ Y=A'^{1/2}v\), and use the exact coherent marked operator \(M=A'^{1/2}P(F-2)C^\dagger A'^{-1/2}\); scalar \(P(F-2)\) commutes with the slice dressing. Then \(\|X\|\le1,\ \|Y\|\le\|v\|\), \(\|M\|\le r^{-1/2} c_q\|v\|\), and
\[
 \langle Y,MX\rangle=\langle v,A'v\rangle\ge r\|v\|^2.
\]
For any \(w=u,v\), the exact identity
\[
 S^{-1}A'^{1/2}w=(\|T\|/a_+)A'^{-1/2}K^{-1}w
\]
is an assertion on the range of \(S\), proved by multiplying the displayed right side by \(S\). Using \(\|T\|\le a_+\lambda_0^{L_b}\) bounds its norm by \(r^{-1/2}k_q^{-1}\|w\|\). This is one inverse power only, on the explicitly dressed finite kinetic-band tests; repeated inverse heat powers on these states need not exist.

## Spectral compression, then insert the actual heat factors

For \(E=\mathbf1_{[\eta,1]}(S)\), the last inverse bound implies \(\|(1-E)X\|\le\eta r^{-1/2}k_q^{-1}\) and \(\|(1-E)Y\|\le\eta r^{-1/2}k_q^{-1}\|v\|\) by scalar spectral calculus. Dropping the two tails therefore changes \(\langle Y,MX\rangle\) by at most \(2\eta r^{-1}k_q^{-1}c_q\|v\|^2=r\|v\|^2/2\). On the compressed subspace the compensating inverse heat powers are bounded. Specifically,
\[
\begin{aligned}
 \frac r2\|v\|^2
 &\le|\langle EY,MEX\rangle|\\
 &=|\langle S^{-\ell}EY,\,(S^\ell M S^s)\,S^{-s}EX\rangle|\\
 &\le\eta^{-(\ell+s)}\|v\|\cdot\|S^\ell M S^s\|_2.
\end{aligned}
\]
Dividing by \(\mathcal Z^{1/2}\) and squaring gives the claimed Gram norm. We have not removed these heat factors or replaced the normalized vacuum by a bare one; the explicit \(\eta^{2(\ell+s)}\) cost records the actual original heat powers.

If only a crude numerical upper bound for \(\mathcal Z\) is desired, use \(\operatorname{Tr}_{\rm phys}S^{N_t}\le\operatorname{Tr}_{\rm phys}S\) and \(\|T\|\ge a_-\lambda_0^{L_b}\) by the Rayleigh quotient of \(A^{-1/2}u\). Then
\[
 \mathcal Z\le
 r^{-1}\dim(\mathcal F)
 \left[\sum_{j=0,1/2,\ldots}(2j+1)^2 \lambda_j/\lambda_0\right]^{L_b}.
\]
The single-link sum is finite by the factorial large-order Bessel coefficients of the native Wilson kernel, and this upper bound can be made directed using its positive series. Stating the physical \(\mathcal Z\) in the main bound avoids unnecessarily losing this trace cost. With a family of cutoff-dependent normalizations the displayed \(r,k_q,\mathcal Z,\ell+s\) still need comparison at the physical scale. This supplies no such comparison, physical gap-window masses, literal fixed-plane contacts, or X4 completion.
