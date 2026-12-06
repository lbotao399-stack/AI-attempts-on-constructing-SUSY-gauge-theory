# Critical dyadic transfer can lose two logarithms

This is an exact operator obstruction to a proposed B08.5 estimate, not a new donor gauge configuration or a score claim. It sharpens the gap in the previous off-block transfer lemma: the exponent \(\eta=1\) cannot replace \(\eta>1\) solely using a local covariant Weyl bound, form domination, and separate shell norms.

## Critical estimate and counterexample
Let \(Q=\mathbf 1_{(0,u]}(B)\) and let \(P_j\) be the individual dyadic high-energy spectral bands of \(L\). A hypothetical proof uses the two estimates
\[
 \|P_j x\|\lesssim \lambda_j,\qquad \|QP_j\|\lesssim u/\lambda_j.
\]
Each band contributes \(O(u)\) to \(Qx\); it is not legitimate to square before summing without information on their mutual image directions.

For integer \(J\ge1\), choose \(u=2^{-J-3}\), \(\lambda_j=2^ju\) for \(2\le j\le J+1\), and work in dimension \(J+1\). Let \(L=\operatorname{diag}(0,\lambda_2,\ldots,\lambda_{J+1})\). Define
\[
 w_0=1,\quad w_j=-\frac{u}{\lambda_j-u},\quad
 b=(u-L)w=u(1,\ldots,1),\qquad B=L+\frac{bb^*}{w^*b}.
\]
The denominator is \(u d\), \(d=1-\sum_{j=2}^{J+1}(2^j-1)^{-1}>1/3\): termwise \(1/(2^j-1)\le(4/3)2^{-j}\). Thus \(B\ge L\), the positive screen is rank one with norm less than \(3(J+1)u\), and \(B\) is a positive contraction since \(\|L\|=1/4\) and \(3(J+1)u\le3/8\). We have \(Bw=uw\) exactly; by min-max every other eigenvalue is at least \(4u\), so \(Q=ww^*/\|w\|^2\).

Take \(x=Z^{-1}(0,\lambda_2,\ldots,\lambda_{J+1})\) with \(Z^2=\sum\lambda_j^2\in[1/16,1/12]\). Its local \(L\)-spectral weight below any \(r>0\) is at most \((4/3)r^2/Z^2\), by the geometric sum; the corresponding local heat estimate is \(O(t^{-2})\) by integration by parts, without a volume floor. The local shell norms are exactly \(\lambda_j/Z\), and \(\|QP_j\|=u/[(\lambda_j-u)\|w\|]\le(4/3)u/\lambda_j\). Nevertheless
\[
 \|Qx\|^2
 =\frac{u^2}{Z^2\|w\|^2}\left(\sum_{j=2}^{J+1}\frac{\lambda_j}{\lambda_j-u}\right)^2
 \asymp u^2 J^2.
\]
In particular the growth over \(u^2\) survives a rank-one positive screen tending to zero in norm; rank control and Loewner domination do not resolve it. All high bands feed the identical low direction with the same sign. If a separate lowest pair is deflated first, one may append a direct summand below \(u\), let \(x\) vanish on it, and remove it again. Tensoring with an auxiliary Kramers identity doubles multiplicities without changing the normalized scalar calculation.

## Native supplier that would avoid the loss
For the original overlap \(B\), set \(v_j=QP_jx\) with the actual anchor and, if used, measure weighting or fixed exact deflation applied consistently. The high-block contribution is precisely
\[
 \Big\|\sum_j v_j\Big\|^2=\sum_{i,j}\langle v_i,v_j\rangle .
\]
A uniform square-summed leakage \(\sum_j\|v_j\|^2=O(u^2)\) plus a uniform frame bound on the normalized nonzero images suffices; alternatively a direct bound on the summed signed cross-band expectation is enough, and does not require positivity of each cross band. For a dyadic kernel \(|\langle v_i,v_j\rangle|\le C 2^{-\epsilon|i-j|}a_i a_j\), the row-sum bound gives \(C_\epsilon\sum a_j^2\); critical pointwise \(a_j=O(u)\) alone still leaves one logarithm. The native estimates must therefore either gain an off-scale power, pay a square-summed budget, or demonstrate signed cancellation that is not an operator-form consequence. A calculation of \(\|QP_j\|\) for each band alone is insufficient.
