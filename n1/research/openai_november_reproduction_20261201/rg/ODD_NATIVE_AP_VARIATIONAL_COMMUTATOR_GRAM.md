# A weighted odd source variational test at the original AP clock

Take a real family of Hermitian gauge-invariant odd Clifford marks \(O_i\) on the original positive transfer space, with no assertion that the associated real planes are invariant. Keep both AP arcs in
\[
 (G_t)_{ij}=\operatorname{Re}\operatorname{Tr}(T^{N-t}O_iT^t O_j)/Z .
\]
For any real \(c\), \(h_c(t)=c^\top G_t c\) is the original positive spectral sum of the odd mark \(O_c\) at that clock. Parity restricts to true odd transitions; it does not drop off-diagonal source interference. Put \(D_r=G_{r-1}+G_{r+1}-2G_r\). In transfer spectral variables the weight of this matrix relative to the \(r\)-clock weight is \(2(\cosh \omega-1)\) for each transition gap \(\omega\). In particular \(D_r\succeq0\), and the number \(\lambda=c^\top D_rc/(c^\top G_rc)\) majorizes the mean squared gap under the native marked spectral law at \(r\).

If \(c^\top G_rc\ge\alpha\, c^\top G_0c>0\), then the AP ratio at a later clock \(T_0\) is the spectral expectation of \(e^{-(T_0-r)\omega}\) under that same \(r\)-law. Jensen and Cauchy–Schwarz give
\[
 h_c(T_0)\ge\alpha h_c(0)e^{-(T_0-r)\sqrt{\lambda}}.
\]
Thus at \(r\asymp N/\log N,\ T_0=N/3\), a polynomial \(\alpha\) and relative curvature \(\lambda=O(r^{-2})\) give polynomial retention. One can look for this with a generalized eigenvalue test for \(D_r,G_r\) on the subspace with certified \(G_r\) lower margin relative to \(G_0\). This is a true weighted alternative to requiring small unweighted leakage of every individual real odd plane. It does not by itself give a cutoff-independent continuum field normalization or close X3.

In a \(G_0\)-orthonormal subfamily, observed \(g=c^\top G_rc,\ d=c^\top D_rc\) for unit \(c\) and operator uncertainties \(\epsilon_G,\epsilon_D\) give prospective certifiers \(g-\epsilon_G>0\) and \((d+\epsilon_D)/(g-\epsilon_G)\). For \(g\) of order \(r^{-p}\), the curvature needs error at the smaller scale \(o(r^{-p-2})\). Direct positive commutator-Gram computation avoids cancellation between three separate \(r^{-p}\)-scale readings, but actual native bounds and measurements at this precision are still missing.
