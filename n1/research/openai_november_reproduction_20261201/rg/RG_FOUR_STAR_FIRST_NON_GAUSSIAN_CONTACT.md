# First non-Gaussian source covariance on the aligned native patch

Use the exactly covariantly aligned [four-star chart](RG_FOUR_STAR_TRANSVERSE_HOLONOMY.md) at fixed positive sea mass away from zero, with all transported neighboring pairs retained. For each Wilson bond, let \(x,y\) be Lie coordinates in a common transported color frame. For a frozen outer link take \(y=0\). The exact SU(2) scalar product of the two unit quaternions gives
\[
 \beta A(e^{-ix/\sqrt\beta}e^{iy/\sqrt\beta})
  =\frac12\|x-y\|^2-\frac1\beta
       \left(\frac{\|x-y\|^4}{24}+\frac{\|x\times y\|^2}{6}\right)+O(\beta^{-2})
\]
on bounded tangent sets. Write the quartic in parentheses as \(B(x,y)\). The second term inside it is a genuinely non-Abelian correction. The local Haar log factor contributes \(-\|x\|^2/(3\beta)\) at each free link. The full positive Pfaffian log contributes its original linear term at order \(\beta^{-1/2}\) and its Hessian \(H_{\rm Pf}\) at order \(\beta^{-1}\) in the unscaled local angles.

Let \(G\) be the full Gaussian covariance before projecting to marked roots. The first connected covariance correction is
\[
 \operatorname{Cov}(X)=G+
 \beta^{-1}G\left[\sum_{\rm bonds}\mathbb E_G\,\operatorname{Hess}B-\tfrac23 I+H_{\rm Pf}\right]G
 +o(\beta^{-1}).
\]
Indeed the covariance derivative against a quartic is Gaussian double integration by parts. A pure linear tilt only translates a Gaussian, so its square contribution cancels from the connected covariance at this order. The finite patch has a unique aligned minimum from fixed boundary anchoring, compact positive gap away from that minimum, and bounded positive-sea Pfaffian relative derivatives from local finite-rank changes. A shrinking angle cap with growing tangent radius permits the local expansion with Gaussian tails, while the compact complement is exponentially suppressed. The covariant edge factors remain in every Hessian before projection of the source contacts. Neither the Gaussian formula nor this correction asserts that the actual ambient measure is mostly in such aligned charts.

For an auditable finite contraction in the bond frame, let \(A=\mathbb E xx^\top\), \(B_0=\mathbb E yy^\top\), \(C=\mathbb E xy^\top\), \(V=A+B_0-C-C^\top\). The difference quartic gives diagonal blocks \(K=(\operatorname{tr}V)I/6+V/3\) and off-diagonal blocks \(-K\). The cross-product quartic gives \(xx\) block \((\operatorname{tr}B_0 I-B_0)/3\), \(yy\) block \((\operatorname{tr}A I-A)/3\), and \(xy\) block \((2C-C^\top-\operatorname{tr}C I)/3\). Transport the \(y\)-legs back before summing the bonds.

At an adjoint half-turn \(R^2=I\), the exactly aligned pure gauge/Haar chart with identical reflected boundary weights has the unfolded symmetry \(q_j\mapsto q_{-j}\), \(q_{j+4}=R q_j\) (and corresponding reflected leaves). It fixes root 0 and rotates root 2 by \(R\). The transverse opposite-root correlator vanishes exactly by symmetry at every \(\beta\). Thus for the full positive sea any leading transverse opposite-root covariance correction from a non-reflection-invariant Pfaffian is in the \(G H_{\rm Pf}G\) term; Wilson and Haar corrections have no such term separately. If the Pfaffian tilt is also reflection-even, the exact symmetry applies with it included.
