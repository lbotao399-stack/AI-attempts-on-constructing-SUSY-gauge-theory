# Why the reflected-copy sign cone does not by itself imply a cross-history kernel

The native reflected-copy theorem is pointwise on a doubled reflected history. A simple half-history matrix example shows the need for additional **gauge link structure** to conclude reflection positivity after mixing different histories. This example is not claimed to be a Wilson operator of an admissible gauge history, and is not a counterexample to ambient B02.

Take two half sites with four spin labels on each. Let \(Z=\mathrm{diag}(1,-1)\), \(J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\), \(T=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\), put \(\gamma_4=Z\otimes I_2\), \(C_{\rm spin}=J\otimes I_2\), and \(\gamma_5=T\otimes iJ\). Extend spin matrices block-diagonally over the half sites, and let \(\Gamma\) be half-swap times \(\gamma_4\). These choices obey \(\gamma_5^*=\gamma_5\), \(\gamma_5^2=1\), \(\{\gamma_4,\gamma_5\}=0\), \(C^T=-C\), \((C\gamma_4)^T=C\gamma_4\) and \(\gamma_5^T=C\gamma_5C^{-1}\) (ordinary transpose in the charge identity). Fix \(p>0\). For positive half parameters \(a,b\), use the block pencil
\[
 X(a,b)=
 \begin{pmatrix}
 aI &-p\gamma_4\\
 p\gamma_4 &bI
 \end{pmatrix}.
\]
Then \(X(a,b)^*=\gamma_5 X(a,b)\gamma_5=\Gamma X(b,a)\Gamma\) and \(X(a,b)^T=C X(a,b) C^{-1}\). On the doubled history \(a=b\), \(K=\Gamma X(a,a)\) is Hermitian with \(K_{++}=pI\), \(K_{--}=-pI\), making the exact sign-matrix diagonal cone available. The pencil never closes its polar gap at positive \(a,b\).

At unequal histories the block \(\gamma_4\) labels split \(X\) into two identical-multiplicity types of \(2\times2\) real matrices, each with positive determinant \(ab+p^2\). Its proper polar rotation has cosine
\[
 \frac{a+b}{\sqrt{(a+b)^2+4p^2}};
\]
this follows by imposing rotation-transpose times \(X\) symmetric and positive, or by the exact two-dimensional polar formula. Therefore for \(D=(I+\operatorname{polar}X)/2\), the determinant on each spin type and copy is \(f(a+b)\), where \(f(s)=(1+s/\sqrt{s^2+4p^2})/2\). The full determinant is \(f(a+b)^4\); the oriented Majorana Pfaffian, normalized by the unit form, is \(f(a+b)^2\), positive by continuation from \(m I+(1-m)D\) at \(m=1\). The charge transpose relation for the polar operator also follows directly from the two rotation blocks; thus this is a legitimate finite Pfaffian algebra example.

The function \(f\) is positive and strictly concave for \(s>0\), since
\[
 f''(s)=-\frac{6p^2s}{(s^2+4p^2)^{5/2}}<0.
\]
It is strictly log-concave too. Hence for \(a\ne b>0\), \(f(a+b)^2>f(2a)f(2b)\). The symmetric two-history **vacuum** Pfaffian kernel has diagonal entries \(f(2a)^2,f(2b)^2\), off-diagonal entry \(f(a+b)^2\), and strictly negative determinant. Positive one-history weights \(w(a)w(b)\) cannot repair this toy kernel since they act by diagonal congruence.

Thus even charge transpose, a polar gap, \(\gamma_5\)-Hermiticity, history-exchange reflection covariance, and the exact reflected-copy sign cone together do not give positive type for general off-diagonal half-history matrices. A proof for the physical theory must use additional information about actual Wilson spatial and temporal links, their shared boundary integration, or the observable class. The example has no physical Wilson action, boundary Haar or admissibility realization and cannot be used to assert a negative physical Gram.
