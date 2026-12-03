# A quadratic Wilson source contact on the same two-star history

Use the [two-star retained Gaussian](RG_RELEASED_NEIGHBOR_STAR_CROSS_COVARIANCE.md). Given the two root tangents \(x_1,x_2\), the facing leaves have conditional means \(m_1=(6x_1+x_2)/35,\ m_2=(x_1+6x_2)/35\). Their variance is \(aI=6I/35\) and cross covariance \(bI=I/35\) in the same transported color frame. For \(D_i=x_i-Y_i\), \(Q_i=|D_i|^2/2\), Gaussian contraction gives
\[
\mathbb E[Q_i\mid x]=3a/2+|x_i-m_i|^2/2,\qquad
\operatorname{Cov}(Q_1,Q_2\mid x)=3b^2/2+b(x_1-m_1)\cdot(x_2-m_2).
\]
In particular the conditional mixed action contact at \(x=0\) is \(3/2450\) in the scaled Wilson action. This persists despite having disjoint bare pivots.

More generally put \(C=\begin{pmatrix}a&b\\b&a\end{pmatrix}\otimes I_3\), \(d=(x_1-m_1,x_2-m_2)\), and \(S=\operatorname{diag}(s_1 I_3,s_2 I_3)\). The complete limiting log generator is
\(-\frac12\log\det(I-CS)+\frac12d^\top S(I-CS)^{-1}d\) for small sources. It follows by completing the conditional Gaussian square and has uniform integrability in a small source neighborhood on fixed bounded root charts, from the finite-star positive Hessian. For varying native exteriors, the quadratic source is the scaled action minus its center value and exact linear tangent component. The original uncentered action retains that linear piece and its transported frame.

At an exactly aligned exterior and root zero the simultaneous quaternion inversion of the two leaves fixes the pure local Wilson law and both root-leaf action marks. If the original positive-sea log Pfaffian tilt has bounded first and second local derivatives, symmetrizing the tilt cancels its linear tangent term and gives an \(O(\beta^{-1})\) correction to these even quadratic contact readouts after localization. At merely prevalent near-alignment one cannot use this exact symmetry. No growing-patch or signed source matching is established.
