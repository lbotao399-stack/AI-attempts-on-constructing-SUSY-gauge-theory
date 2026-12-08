# B02: one-sided physical-mass transport through clipped odds

Keep the original four two-cut seam rows and physical Pfaffian. Set \(A=N^3\) and suppose the chosen half fields give the proved heavy contrast \(\ell(M)=\sum_i\sigma_i\log K_i(M)\le-cA\), with \(\sigma_i\in\{-1,1\}\) and \(\sum_i\sigma_i=0\). Normalize each \(K_i(m)/K_i(M)\) by the same background factor \(p_m(U_*)/p_M(U_*)\), calling the normalized ratio \(R_i\). That factor cancels from \(\ell(m)-\ell(M)\).

At a fixed cutoff \(d>0\), define the small-singular loss
\[
 \Psi_j(V)=\sum_k \log\!\left(d/s_k(L_j(V))\right)_+,\qquad j=m,M.
\]
Here the positive part is applied to the logarithm. Split the log absolute determinant into \(\sum_k\log\max(s_k,d)-\Psi_j\). The clipped scalar logarithm is \(1/d\)-Lipschitz. The singular-value trace inequality and the Pfaffian power \(1/2\) therefore give, with \(b_i=(2d)^{-1}\sup_V\| L_m-L_M\|_1\),
\[
 e^{-b_i}\,E_{i,M} e^{(\Psi_M-\Psi_m)/2}
 \le R_i\le e^{b_i}\,E_{i,M} e^{(\Psi_M-\Psi_m)/2}.
\]
All expectations are on the true heavy row. The earlier comparison with the uniformly invertible clipped heavy odds shows \(\Psi_M\le C\log(1/M)n_{\rm bad}\). The native heavy seam moment at the coefficient \(C\log(1/M)=O(\log\beta)\) bounds the remaining upper expectation by \(e^{o(A)}\), because \(\Psi_m\ge0\). In particular the physical singular-value loss needs no separate upper estimate in the rows with \(\sigma_i=+1\).

To bound the negative-sign rows, it suffices to find events \(E_i\) under the same true heavy law with
\[
  -\log\Pr_{i,M}(E_i)+\tfrac12\sup_{V\in E_i}\Psi_m(V)\le e_i A.
\]
Since \(\Psi_M\ge0\), restriction to \(E_i\) gives \(\log R_i\ge-b_i-e_i A\). Thus the negative contrast transfers if \(\sum_i b_i/A+\sum_{\sigma_i=-1}e_i\) is bounded strictly below \(c\) at large cutoff. In particular an \(e^{-o(A)}\)-probability event with only \(o(A)\) small-singular loss is enough if \(b_i=o(A)\).

The endpoint estimate needs a regular clipped comparison and a moderate-loss event in the two negative-sign rows. It does not require inverse moments, a typical-event result, or a bad-site moment with coefficient \(O(\log N)\). Neither endpoint input has been established at \(m=c_0/N\) here.
