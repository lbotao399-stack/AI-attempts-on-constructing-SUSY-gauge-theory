# Diagonal Gram reads for the heavy opposite-branch term

Keep the [original signed gap decomposition](WARD_HEAVY_SECANT_BRANCH_SUPPLIER.md) and the [same-branch affinity bounds](WARD_HEAVY_INTRABRANCH_AFFINITY.md). Write \(u=e+b\), \(A=\|u\|^2\), \(d=\operatorname{Re}\langle u,e\rangle/A\), \(a=A|\sinh E|\), and \(Z_{\sigma,q}=\int_{\sigma E>0} a e^{qhE}\), where \(q=\pm1\). For opposite-branch pairs \(E>0>F\) with the favorable orientation \(d(E)-d(F)\), integrate each marginal of \(a(E)a(F)\sinh[h(E-F)]\). The kernels are
\[
 K_+(E)=\tfrac12(e^{hE}Z_{-,-}-e^{-hE}Z_{-,+}),\qquad
 K_-(F)=\tfrac12(Z_{+,+}e^{-hF}-Z_{+,-}e^{hF}).
\]
They are positive where the opposite branch has nonzero mass, since the integrand defining each kernel has strictly positive sinh. The marginal measures \(aK_\pm\) both have mass \(M=(Z_{+,+}Z_{-,-}-Z_{+,-}Z_{-,+})/2\). Empty branches contribute zero.

The desired cross contrast \(J\) is the difference of the two integrals of \(d\) against these measures. The identity \(2\operatorname{Re}\langle u,e\rangle=A+\|e\|^2-\|b\|^2\) removes the common mass term. Thus \(J\) is half the difference of the two diagonal electric-minus-magnetic reads with weights \(|\sinh E|K_\pm\). Expanding \(K_\pm\) gives a linear combination of the two original clock orientations, with identical \(Z_{\sigma,q}\) in every source channel.

Alternatively \(d=1-\operatorname{Re}\langle u,b\rangle/A\) on the positive branch and \(d=\operatorname{Re}\langle u,e\rangle/A\) on the negative branch. Cauchy bounds the contrast by \(J\ge M-\sqrt{M Q_+}-\sqrt{M Q_-}\) with \(Q_+=\int_{E>0}|\sinh E|K_+\|b\|^2\) and \(Q_-=\int_{F<0}|\sinh F|K_-\|e\|^2\). This sufficient condition pays only the wrong channels in the actual cross-pair marginals. If \(J\) exceeds the sum of the two same-branch bounds, the signed secant has the desired sign in this orientation. The absolute pointwise formula involves no division on \(A=0\); the off-diagonal Gram then vanishes there and the sufficient loss estimate can simply retain any nonnegative diagonal contribution. Use the complete original source and check the orientation before inserting this in a Ward sign certificate.

Exact verification: 3,000 BigInt assertions on 500 coherent finite Gram fixtures with two gaps per branch checked the marginal factorization and squared Cauchy bounds. Native matched heavy-mass moments at \(m=-1/2\) have not been evaluated.
