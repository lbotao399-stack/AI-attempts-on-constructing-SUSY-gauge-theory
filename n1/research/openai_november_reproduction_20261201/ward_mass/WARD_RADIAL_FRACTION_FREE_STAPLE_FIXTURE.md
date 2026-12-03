# Fraction-free projected likelihood at a near-full staple

Use the [projected Ward likelihood](WARD_RADIAL_PROJECTED_LIKELIHOOD.md) with \(y=(1+x)/2\), radial Haar \(\operatorname{Beta}(3/2,3/2)\), tilted reference \(T_L(ty)=\sum_{j\le L}(ty)^j/j!\), and original \(e^{ty}\). For integer \(t>0\), define
\[
N_{J,k}=\sum_{j\le J}t^j(J!/j!)\,4^{J-j}\,\operatorname{Cat}_{j+k+1}.
\]
Then the unnormalized Taylor moment of \(y^k\) is \(N_{J,k}/(J!4^{J+k})\), since \(\mathbb E_{\rm Haar}y^n=\operatorname{Cat}_{n+1}/4^n\). Generate the weights descending by \(w_J=t^J\), \(w_{j-1}=4j w_j/t\). For basis \((4y)^k\), the degree-five Gram is \(A/N_{L,0}\) with integer \(A_{ij}=N_{L,i+j}\). Let \(d_k=N_{P,k}N_{L,0}-N_{L,k}N_{P,0}\) for a high order \(P>L\). Its exact projected squared discrepancy is
\[
 D_P=-\det\begin{pmatrix}A&d\\ d^\top&0\end{pmatrix}/(\det A\,N_{L,0}N_{P,0}^2).
\]
Use fraction-free Bareiss elimination with exact divisions, and generate absolute adjugate entries the same way. This avoids solving a dense rational Vandermonde-like system.

For \(P+2>t\), set \(\epsilon=(t^{P+1}/(P+1)!)/(1-t/(P+2))/Z_P\), \(Z_P=N_{P,0}/(P!4^P)\). Then each normalized exact moment of \(y^i\) differs from the degree-\(P\) moment by at most \(\epsilon\), because \(0\le y^i\le1\) and the original law is a positive remainder mixture. Let \(S=\sum_{ij}4^{i+j}|(A^{-1})_{ij}|N_{L,0}\). The projected original discrepancy is at most \(1.01D_P+101S\epsilon^2\) by the squared-norm triangle inequality. Compare the pointwise-likelihood sufficient bound \(w^2/[4(1+w)]\), \(w=\operatorname{tailUpper}(L)/T_L(t)\), on the same reference.

Executed exact BigInt determinant and bound comparisons at \((t,L,P)=(172,215,330)\). The projected upper enclosure is about \(1.776\times10^{-8}\) versus \(1.300\times10^{-7}\) from the pointwise-likelihood bound, a ratio about \(0.137\); an exact cross-product check confirmed more than a factor three improvement. This scalar tilt is near \(2\beta\cdot 6\) for \(N=36,\beta=4\log 36\); it is a representative rational one-link test, not an evaluation on a sampled physical exterior. The numbers bound the squared likelihood error, not the sign margin or the reduction in actual \(\chi^2\).

For general rational quaternion staple \(v\), use the orientation-free one-link generator
\[
 \int q^\alpha T_K(C+v\cdot q)\,dH
 =\partial_v^\alpha\sum_{k=0}^{\lfloor(K+|\alpha|)/2\rfloor}
  \frac{(v\cdot v)^k}{4^k k!(k+1)!}T_{K+|\alpha|-2k}(C).
\]
Hold the rational shift \(C\) fixed under differentiation and choose \(C\ge\|v\|\) for positivity. The identity follows from the radial Haar moments in the truncated exponential followed by the derivative. Reinsert the common \(e^{-C}\) if comparing different frozen exteriors. Exact independent replay: 525 marked radial beta moment tests and 105 orientation-free rational staple tests against direct Haar monomial expansion. None integrates the full native Ward mark.
