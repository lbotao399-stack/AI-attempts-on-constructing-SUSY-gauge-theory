# Confluent positive normal-square PV: UV suppressed down to the running mass with no asymptotic gate loss

Keep literal \(M=D+W\), actual \(\omega=1_{\mathcal E}p_W\operatorname{Tr}W_-\), its exact positive orientation, and all original sources. Put \(B=M^\dagger M\), choose \(v=\tau^2\asymp\beta^{-2}\), \(q=v(B+v)^{-1}\), and let \(k\ge1\) be chosen later. Define the positive auxiliary proxy
\[
 \log F_{h,k}=\tfrac14\operatorname{Tr}\Big[\log(B+v)-\sum_{m=1}^{k-1}\frac{q^m}{m}\Big],\qquad r_k=p_W/F_{h,k}.
\]
For each scalar \(\lambda>0\), the residual exponent is \(\log(\lambda/(\lambda+v))+\sum_{m<k}q(\lambda)^m/m=-\sum_{m\ge k}q(\lambda)^m/m\le0\); at \(\lambda=0\) the residual is zero. Thus \(r_k\in[0,1]\) without any binomially large hard coefficients. All auxiliary terms are absorbed positively in the conditional finite-range reference when approximated by the same local trace method; their ratio against the **literal** original \(p_W\) is retained exactly. This does not replace the physical gauge law or source.

Initially shift \(M\) by \(\epsilon I\), \(\epsilon>0\), solely to interpret derivatives before removing the regulator. Differentiating the scalar jet gives
\[
 \partial\log r_k=\tfrac12\Re\operatorname{Tr}[S_k(B)M^\dagger V],
 \quad S_k(B)=B^{-1}q^k,\quad H_k=M S_k(B)M^\dagger,\qquad V=\dot M .
\]
The derivative follows from \(d_\lambda[-\sum_{m\ge k}q^m/m]=q^k/\lambda\), and trace function differentiation. On the left singular slots \(H_k=q(\lambda)^k\); the genuine two-positive-pin differential bound is the same as for the binomial split. Mixed soft–hard traces vanish exactly because \(S_k(B)\) commutes with right singular projectors and \(M^\dagger\) intertwines left and right. On the hard branch \(\lambda\ge s^2\), the amplitude operator norm is
\[
 \|S_k(B) M^\dagger P^h_L\|
 \le s^{-1}\left(\frac{v}{s^2+v}\right)^k.
\]
Thus at \(s=\sqrt v\asymp\beta^{-1}\), choose \(k=\lceil 4\log_2\beta\rceil\) to get hard derivative \(O(\beta^{-3})\) pointwise on admitted fields with the actual unit-link trace-norm derivative \(\|V\|_1\le C\). Exact anchor physics and the deep singular branch below the running mass remain in the residual; no inverse-free estimate of that branch is inferred. The normalized squared high-only pressure is at most \(O(\beta^{-6})\) before any thermal integration gain, by boundedness and dominated convergence of \(r_{k,\epsilon}\to r_k\) at each finite lattice.

## Preserve the same true receiver gate when k grows

Use the accretive doubled hard block \(\mathcal M_\tau=\begin{psmallmatrix}\tau I&-M^\dagger\\M&\tau I\end{psmallmatrix}\), \(G=\mathcal M_\tau^{-1}\), and upper fixed block projector P. Then q is the upper compression \(\tau P G P\), a positive contraction. At the actual field strengthen the receiver start gate to \(\|GF_\ell\|+\|F_\ell G\|\le K\sqrt{\mathcal B}\) with \(\mathcal B=O(\beta\log(2+\beta))\) under the prior natural action shell or \(O(\beta)\) under the tighter uniform cap. This still gates all but an arbitrarily small fixed fraction of actual temporal links: the spatial weights \(F_\ell\) have bounded square sum and \(\|G\|_{\rm HS}^2=O(V\mathcal B)\). The same exact localized Dyson formulas at a rotation radius \(c_K/\sqrt{\mathcal B}\) control both orientations on every admitted receiver, not only the pin-compressed inverse. The two applied derivatives of \(\mathcal M_\tau\) are literal sign/contact variations. Each factors as \(F_\ell E F_\ell\) with \(\|E\|_1\le C\), as follows by entrywise summation of the exponentially localized twice-resolvent pin kernels (use a weight exponent F slower than the resolvent weights), and the local W derivative bounds.

Now \(q'=-\tau P G\dot{\mathcal M}_\tau G P\),
\[
 q''=2\tau P G\dot{\mathcal M}_\tau G\dot{\mathcal M}_\tau G P
             -\tau P G\ddot{\mathcal M}_\tau G P .
\]
With the two weighted columns and \(\|q\|\le1\), they imply \(\|q'\|_{\rm HS}\le C_K\tau\mathcal B\), \(|\operatorname{Tr}q^m q'|\le C_K\tau\mathcal B\), \(|\operatorname{Tr}q^m q''|\le C_K\tau\mathcal B^{3/2}\). Differentiating the harmonic sum cancels its factor 1/m on first variation; its second variation has at most m−1 cross terms, each bounded by \(\|q'\|_{\rm HS}^2\). Consequently the harmonic part costs at most \(C_K k\tau\mathcal B=o(\sqrt{\mathcal B})\) in gradient and
\[
 C_K(k\tau\mathcal B^{3/2}+k^2\tau^2\mathcal B^2)=o(\mathcal B)
\]
in receiver Hessian for \(k=O(\log\beta)\), \(\tau\asymp\beta^{-1}\). The leading hard log determinant has its already proved \(O_K(\sqrt{\mathcal B})\) gradient and \(O_K(\mathcal B)\) Hessian. Thus the exact gate/sieve scale does **not** acquire an asymptotic k loss. Unconditionally over the full proxy domain the crude shifted inverse norm gives a log-Lipschitz constant \(O(k/\tau+\beta)\), still only polylog in N for the summable high-spin bound.

For finite-range absorption, approximate \(q=v(B_l+v)^{-1}\) by the positive truncated geometric series in \(I-(B_l+v)/\Lambda\), using a fixed \(\Lambda\) above its norm. It is a contraction and its first two derivative errors decay as the truncation contraction to order \(K\), times polynomial inverse powers of v. Applying finite powers \(m<k\) to the contraction increases errors only by polynomial in k at fixed derivative order. Together with prior trace-log and Chebyshev approximations, one can make value and two derivative errors \(O(N^{-A})\) for any fixed A with support radius \(O(l\,v^{-1}\log N\,k)\) for \(l=N^\epsilon,\ 0<\epsilon<1\). Thinning remains viable at that support radius. No soft Hellinger supplier below \(s\) is closed by this construction.
