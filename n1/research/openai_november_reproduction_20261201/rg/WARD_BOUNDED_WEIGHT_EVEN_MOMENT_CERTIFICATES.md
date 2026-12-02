# Finite even-moment certificates for bounded-weight sign robustness

Use the [exact bounded-weight determinant criterion](BOUNDED_WEIGHT_WARD_DETERMINANT_CRITERION.md) with \(A=\mathbb E X\) invertible, \(\eta=(b-1)/(b+1)\), finite real matrix size \(d\), and a proven uniform bound \(\|X\|_{\rm op}\le B\), \(B>0\). The expected value here is in the stated *positive base law* for that criterion. The physical signed measure is not substituted for this law. The common bounded weight is dealt with through the exact support test. This note gives finite sufficient witness data involving ordinary even moments rather than pointwise absolute-value integration.

For \(-1\le x\le1\), write \(x=\cos\theta\). Integrating \(|\cos\theta|\cos(2j\theta)\) on its two smooth half intervals gives the even cosine series
\[
 |x|=\frac2\pi+\frac4\pi\sum_{j\ge1}
      \frac{(-1)^{j+1}}{4j^2-1}T_{2j}(x).
\]
The coefficients are absolutely summable, so the series is uniformly convergent. From \(|T_k(x)|\le1\) and \(1/(4j^2-1)=\tfrac12[(2j-1)^{-1}-(2j+1)^{-1}]\), the degree-\(2m\) truncation \(P_m\) obeys
\[
 \bigl||x|-P_m(x)\bigr|\le \tau_m:=\frac{2}{\pi(2m+1)}.
\]
In particular for unit \(l,v\), with \(Y=l^\mathsf{T}Xv\), an upper bound on the directional first absolute moment is
\[
 \mathbb E|Y|\le B\left[\mathbb E P_m(Y/B)+\tau_m\right].
\]
This upper bound overestimates the true absolute moment by at most \(2B\tau_m\) if the polynomial moments are exact. The expected polynomial uses only moments of order \(0,2,\ldots,2m\). With certified intervals, compute the same expectation using an even-moment polynomial expansion or exact cubature, enclose \(\pi\) separately, and round the upper endpoint outward. No cancellation between uncontrolled approximations is credited.

Set
\[
 F(v)=\max_{\|l\|=1}\{l^\mathsf{T}Av-\eta\mathbb E|l^\mathsf{T}Xv|\}.
\]
A maximizer exists because the terms are continuous on the compact sphere, and allowing \(l\mapsto-l\) accounts for the sign of the prior absolute numerator. Both \(F\) in \(v\) and its fixed-\(v\) objective in \(l\) are Lipschitz with constant \(L_0=\|A\|_{\rm op}+\eta\mathbb E\|X\|_{\rm op}\le(1+\eta)B\). Choose a finite certified Euclidean \(\delta\)-net of unit \(v\)'s. For each net point \(v_i\), it suffices to present one unit vector \(l_i\) and an interval lower bound on
\[
 l_i^\mathsf{T}Av_i -\eta B\bigl[\mathbb E P_m(l_i^\mathsf{T}Xv_i/B)+\tau_m\bigr]
\]
strictly exceeding \(L_0\delta\). This certifies \(F(v)>0\) on the entire sphere and hence robust determinant sign for every allowed shared weight. Unit directions may be represented by exactly normalized finite rational-coordinate or algebraic vectors with certified covering error.

Conversely, when the exact robust sign holds (equivalently \(F>0\) everywhere), compactness yields a strict uniform margin. Taking sufficiently small nets, sufficiently high finite \(m\), sufficiently accurate moment intervals, and sufficiently dense trial directions in \(l\) must eventually certify it, provided the moments can be approximated to arbitrary accuracy. This is a termination statement only in the strict robust regime; it is not a general decision procedure for exact equality, and the true prescribed reweighting can have the desired sign even if robust sign fails. In particular neither the physical moments nor a cutoff-uniform bound of sufficient strength have been evaluated by this construction.
