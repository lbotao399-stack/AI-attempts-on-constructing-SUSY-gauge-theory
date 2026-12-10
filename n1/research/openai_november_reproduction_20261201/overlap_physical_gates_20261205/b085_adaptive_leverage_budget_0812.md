# Leverage-weighted control selection inside the adaptive collar

This is a geometric input for the sparse complex-witness problem on the original even-lattice regularized seed law. It is not an overlap mass-pressure bound or a scoring result.

Let \(P=WW^*\) be an arbitrary rank \(r\) orthogonal projection in the actual \(n=12V\) site-spin-colour coordinates, \(W^*W=I_r\). Assign each site \(x\) its distinct outgoing link \(\ell(x)\) in a fixed direction; define \(d_i=\exp[-j_{\ell(x_i)}]\) for an internal row at \(x_i\), with the original adaptive collar depths as in the preceding even-torus note. Every sampled site uses just one such link. Denote
\[
L_P=\sum_{i=1}^n P_{ii}\,j_{\ell(x_i)}\le 12\sum_x j_{\ell(x)}.
\]
This inequality costs no inverse radii and uses the actual low-mode leverage in the first expression.

**Sparse determinant bound.** Cauchy–Binet makes \(p_I=|\det W_I|^2\) a probability law on the \(r\)-row subsets. The one-row inclusion probability is \(P_{ii}\): differentiate \(\det(W^*\mathrm{diag}(z)W)\) at \(z_i=1\). Then the expected total row depth of the subset equals \(L_P\). At least half of the minor probability lies on subsets with depth at most \(2L_P\) (if \(L_P=0\) the event has probability one). Among those subsets there is one with
\[
p_I\ge [2\binom nr]^{-1},\qquad \sum_{i\in I}j_{\ell(x_i)}\le 2L_P.
\]
Choose its at most \(r\) outgoing links \(\mathcal L\). For a fixed positive inverse localization length \(c\) put \(\chi_d(x)=\sum_{\ell\in\mathcal L}e^{-j_\ell}e^{-c\,\mathrm{dist}(x,\ell)}\). On the selected rows \(\chi_d(x_i)\ge c_0 d_i\) for a uniform geometric \(c_0>0\). Cauchy–Binet on \(M=W^*\chi_d W\) using that same minor gives
\[
\det M\ge \frac{c_0^r}{2\binom nr}\exp[-2L_P].
\]
Thus one subset simultaneously controls the unweighted minor and the depth. The cost is the expected actual selected low-mode depth, not the largest collar depth times the number of rows. The even-torus tail gives \(L_P\le Cr+CL\): the bounded-depth part contributes at most \(Cr\) by \(\sum_iP_{ii}=r\), and the remainder is bounded by \(O(L)\) since each rough face touches just four links. This gives \(o(V)\) total logarithmic cost when \(r=o(V)\) and \(L=o(V)\). A determinant estimate is not a lower bound on every response eigenvalue.

**Shallow spectral count.** Independently of this sparse choice consider the all-candidate diagonal contraction \(D=\mathrm{diag}(d_i)\). In any orthonormal eigenbasis \(v_a\) of the compression on \(\operatorname{ran}P\), scalar Jensen yields \(-\log\langle v_a,Dv_a\rangle\le\sum_i |v_a(i)|^2 j_{\ell(x_i)}\). Consequently
\[
\#\{\lambda(W^*DW)<e^{-T}\}\le L_P/T .
\]
This permits a low-mode-specific threshold rather than counting every bad site. For example if \(L_P=O(r+V\beta^{-\epsilon'})\), \(r=O(V\log^2\beta/\beta)\), and \(1-\epsilon'<\eta<1\), the number below \(e^{-\beta^\eta}\) is \(o(V/\beta)\). This statement is for the all-candidate compression; it does not imply the same floor for the sparse subset. Neither compression is asserted invariant under the perturbed overlap operator.

These estimates address the geometry of the original collar-compatible controls. They do not prove that any overlap determinant actually responds along the chosen links, nor do they bound the untruncated log carried by the remaining modes. A genuine complex sample with that response and sufficient native seed mass remains necessary.
