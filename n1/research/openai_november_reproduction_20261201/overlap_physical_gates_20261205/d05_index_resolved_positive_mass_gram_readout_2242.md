# D05: index-resolved Gram readout for the separated coefficient

Draft finite-cutoff readout, not an estimate of the native charged weight. Use the original massive law, not a conditional sampler confined to one topology. Adopt the chirality convention \(i_{\mathbb H}=q_+-q_-\); the opposite physical sign interchanges the blocks.

Let \(f,g\) be the actual separated nonnegative compatible pin profiles, with disjoint support. For \(h=mt>0\), write \(X=D^\dagger D\), \(H_h=h^2I+(1-h^2)X\), and
\[
 K=P_+ h^2 (I-X)H_h^{-1} P_+,\qquad
 M_h=\operatorname{tr}_{\mathbb H}(fK)\operatorname{tr}_{\mathbb H}(gK)
       -\operatorname{Re}\operatorname{tr}_{\mathbb H}(fKgK).
\]
The trace counts quaternionic dimensions, i.e. half the complex trace on the compatible block. This is the positive joint profile mark for the chiral physical pin polynomial: by the two-column determinant expansion it sums the two-by-two quaternionic principal minors of \(K\) against the disjoint profile products. The exact \(D=1\) subspace contributes zero to \(K\) and the exact kernel contributes one. On the selected \(i_{\mathbb H}=2\) sector, GW pairing of the nonexceptional chiral blocks, and the exact \(D=1\) factors with \(H_h=I\), give
\[
 \frac{|\operatorname{Pf}(CD_h)|}{|\operatorname{Pf}(CD_m)|}
       =t^2 \frac{\det_{\mathbb H}(H_h|_-)}{\det_{\mathbb H}(H_m|_-)}.
\]
Indeed each shared nonexceptional quaternionic eigenvalue contributes one combined Pfaffian factor; each exact quaternionic zero contributes one mass factor, with the unmatched two on the positive chirality. Thus the actual normalized readout for the positive-mass degree filter is
\[
 W_U(t)=1_{\{i_{\mathbb H}=2\}}\,
 M_h\exp\left\{\tfrac12\operatorname{Tr}_{\mathbb C,-}
                    \log(H_hH_m^{-1})\right\}.
\]
No division by a numerically small \(t^2\) is performed. In the exact \(J=2\) coefficient the two pins live in the selected kernel, where the factors \((I-D)^{1/2}\) act as identity, so this coefficient is the literal separated mark. Extra exact nulls have minimum degree \(J>2\) and do not contribute. This equality at \(J=2\) does not identify arbitrary higher coefficients with literal sources.

For \(\,D=(I+\gamma_5\operatorname{sign}H_W)/2\,\) the selected integer is \(-\operatorname{Tr}_{\mathbb C}\operatorname{sign}(H_W)/4\), not a count of numerically tiny singular values. A certified uniform sign approximation with norm error less than \(2/d\), \(d\) the total complex dimension, certifies the integer by rounding. To propagate numerical error at each \(t\), a certified Hermitian compatible approximation of \(X\) clipped to \([0,1]\), with operator error \(\delta\), gives \(\|\Delta K\|\le\delta/h^2\) by the positive massive resolvent identity, and the logarithm of the determinant factor changes by at most \(d\,\delta/(2h^2)\) by Weyl and the scalar derivative bound. The trace formula for \(M_h\) changes by at most \(C\|f\|\|g\|d^2\delta/h^2\). Gram-minor summation is an alternative to cancellation in the trace expression. These errors pass through the bounded coefficient norm of the discrete degree filter. Neither native integration nor the required positive Ward bound has been computed.
