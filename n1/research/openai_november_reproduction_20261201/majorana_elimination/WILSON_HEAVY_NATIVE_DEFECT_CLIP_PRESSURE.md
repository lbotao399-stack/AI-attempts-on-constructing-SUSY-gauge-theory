# Original AP chart coverage via a defect-only regulator pressure

Keep \(m=-1/2,\beta=4\log N\), actual AP seam, oriented Pfaffian and the exact endpoint defect projector \(P=JJ^\dagger\) of the native bordered chart. Let \(H=\gamma_5D\), \(G=H+iP\) (uniformly invertible in the established chart), \(M=I-iJ^\dagger G^{-1}J=(I+U)/2\). Then \(M\) is a normal contraction with \(\Re M=M^\dagger M\), with the original charge-skew symmetry. In particular the singular values of the reduced skew matrix are those of \(M\) in equal pairs, written \(\sigma_j\in[0,1]\).

For \(0<\theta\le1\) use the actual same-field regularizer \(H+i\theta P\), not a new lattice mass. Its exact ordered Pfaffian reduction has the same regular prefactor \(p_{\rm reg}\), and reduced matrix \(\theta I+(1-\theta)M\) up to its unitary charge form. As normal eigenvalues satisfy \(\Re\lambda=|\lambda|^2\), the exact regulated modulus is
\[
 v_\theta(U)=|p_{\rm reg}(U)|\prod_j \sqrt{\theta^2+(1-\theta^2)\sigma_j^2}.
\]
It dominates the exact native clip at \(\theta\), including Pf zeros. Use \(R_\theta=\int e^{-\beta E}v_\theta\,dU/Z\) with the **original signed** \(Z>0\); \(R_\theta\) is not claimed near one. It includes the original average-sign cost in the limit \(\theta\downarrow0\). Define \(\Pr_\theta\) by this positive regulator weight only to express required absolute error bounds, never to change physical signed normalization.

If at least \(2k\) singular values of the block-diagonal cluster comparison lie below \(a\), Weyl puts at least \(k\) native singular pairs below \(\rho=a+\eta_R\), where \(\eta_R\) is the existing intercluster norm. For \(0<\rho<\theta\), the compact source comass and the exact regular pin transport give on that event
\[
 |\mathrm{Cof}_{2p,\mathrm{native}}(U)|\le
 C_p\,(\text{original pin norms})\,\rho^{-p}
          (\rho/\theta)^k v_\theta(U).
\]
Indeed before restoring the pins the clipped product at \(\rho\) is bounded by \((\rho/\theta)^k v_\theta/|p_{\rm reg}|\); deleting \(p\) pairs costs at most \(\rho^{-p}\). Contractions already in the regular block have fewer than \(p\) transported pairs. This gives direct physical signed-\(Z\) bounds for chart remainders (restricted \(\Pr_\theta\) or worst-case deterministic geometry, times \(R_\theta\)) and applies separately to each history. Small \(k\), or unsuppressed total regulator pressure, is not removed by this argument.

There is a second route to estimating the same exceptional mass from a regulator pressure derivative:
\[
 \theta\partial_\theta\log v_\theta
 = \sum_j\frac{\theta^2(1-\sigma_j^2)}{\theta^2+(1-\theta^2)\sigma_j^2}.
\]
For \(\rho\le\theta\), each pair with \(\sigma_j\le\rho\) contributes at least \((1-\rho^2)/2\). Thus \(\Pr_\theta(\#\{\sigma_j\le\rho\}\ge k)\le 2\theta\partial_\theta\log R_\theta/[k(1-\rho^2)]\) and the analogous cluster-event bound follows by Weyl. Finite-cutoff differentiation is valid under original Haar by boundedness of the matrices and fixed positive \(\theta\); the defect set depends on \(U\) but not on this regulator. The same idea bounds truncated tails of original marked cofactors and is meaningful at physical zeros. No pressure or derivative bound with the physical Ward signal scale has yet been proved.

For separately clipped cut sides, take any partition of defect coordinates compatible with the charge projector. For a principal \(M_j\), the exact relation is \(\Re M_j=M_j^\dagger M_j+E_j\) where \(E_j=\sum_{\ell\ne j}M_{\ell j}^\dagger M_{\ell j}\succeq0\). Hence its regulated side Gram equals \(\theta^2I+(1-\theta^2)M_j^\dagger M_j+2\theta(1-\theta)E_j\), proving that the side regulator modulus also dominates its clip. Write \(D_\theta=\bigoplus_j[\theta I+(1-\theta)M_j]\), \(X_\theta=(1-\theta)(M-\bigoplus_j M_j)\). If \(q=\|X_\theta\|/\theta<1\), the ordered log Pf ratio of the joint regulator to its product side regulator has no linear off-block trace, and its modulus in logarithmic units is bounded by \(\|X_\theta\|_{\rm HS}^2/[4\theta^2(1-q)]\). Thus the hard/soft chart weights can be traded for \(v_\theta\) with this explicit geometric overhead. It is valid for principal cluster compression of \(M\); after other nonlinear elimination, reprove the identity rather than inserting it on a generic final Schur complement.

The unknown original \(R_\theta\), its derivative and the remaining current-relative marked geometry must be certified at the physical cutoff before any heavy Ward sign or score credit.

## Two regulator readings bound the same rare chart event without differentiating a partition

Let \(0<\theta_1<\theta_2\le1\) and fix a threshold \(0<\rho<\theta_1\). For \(W_\theta=|\operatorname{Pf}(H+i\theta P)|\) in the notation above, define
\[
 r=\sqrt{\frac{\theta_2^2+(1-\theta_2^2)\rho^2}
                 {\theta_1^2+(1-\theta_1^2)\rho^2}}>1.
\]
For a configuration with at least \(k\) genuine soft pairs below \(\rho\), the product \(W_{\theta_2}/W_{\theta_1}\) is at least \(r^k\). This follows pairwise because the ratio decreases with \(\sigma^2\), and all other factors are at least one. Equivalently the pointwise nonnegative difference \(W_{\theta_2}-W_{\theta_1}\) dominates \((r^k-1)W_{\theta_1}\) on that event; this version also covers a common zero. Integrating with the original Wilson weight and original signed \(Z\) gives
\[
 \frac1Z\int_{\#\mathrm{soft}(\rho)\ge k} e^{-S_W}W_{\theta_1}
 \le \frac{R_{\theta_2}-R_{\theta_1}}{r^k-1}.
\]
Use this for any event certified by the soft count; for source pins multiply by the pointwise cofactor factors from that event, or take the minimum of this bound and the direct \(R_{\theta_1}\) bound. Measuring regulator pressure at two parameters can now substitute for certifying its derivative; one must still control the original signed normalization, the projected current scale, and the effect of unbounded source weights, if present. There is no claim that the regulator ratio itself is small on the physical heavy trajectory.

The included replay passed 3,072 exact rational eigen-circle and finite-pressure identities.

A second exact replay checked 4,096 global and principal-side Gram identities on noncommuting orthogonal fixtures in a finite field.
