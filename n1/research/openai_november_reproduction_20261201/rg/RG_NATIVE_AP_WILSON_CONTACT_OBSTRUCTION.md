# Native AP Wilson mass-contact obstruction to pointwise scalar kinetic transfer

This is a fixed-field test on the original four-dimensional nearest-neighbor Wilson–Majorana regulator, not a modified source or auxiliary two-by-two determinant. Put all links to identity, take even \(N\ge4\), original temporal antiperiodicity (periodic spatial shifts), \(|m|\le1/2\), including \(m=\mu/N\). Let \(a,b\) be independent *bare onsite Majorana masses*, at the same spatial point and time coordinates \(0,t\), with \(1\le t<N/2\). Keep the Euclidean Wilson convention
\[
 D(p)=1+m+\sum_{i=1}^3(1-\cos p_i)-\cos p_0+
              i\sum_{\nu=0}^3\gamma_\nu\sin p_\nu,
 \qquad \{\gamma_\nu,\gamma_\rho\}=2\delta_{\nu\rho}.
\]
Use the actual skew precision \(CD\); diagonal real scalar mass fields enter \(D\) linearly and locally. At the flat background its Pfaffian is nonzero because \(\sin p_0\ne0\) on the even-cutoff AP grid. Take the logarithm in a local nonzero branch (or of the absolute Pfaffian). The two differentiated marks are
\[
 H_{\rm Pf}(0,t):=-\partial_a\partial_b\log\operatorname{Pf}(CD+a C E_0+b C E_t)\big|_0
   =\tfrac12\operatorname{tr}_{s,c}\big[S(0,t)S(t,0)\big],
 \qquad S=D^{-1}.
\]
This keeps the exact Majorana half and no contact counterterm: the two distinct mass sites do not share an explicit second source derivative of the precision.

## Sign in the original AP Wilson tape

For a spatial momentum \(k\), write \(w=1+m+\sum_i(1-\cos k_i)>0\), \(v^2=\sum_i\sin^2 k_i\),
\(\cosh E=(w^2+1+v^2)/(2w)\), \(r=e^{-E}\), \(d=2w\sinh E\). The AP temporal denominator transform on \(0\le t\le N\) is
\[
 G_t=\frac{r^t-r^{N-t}}{d(1+r^N)}.
\]
Indeed the unrestricted geometric inverse of \(w^2+1+v^2-2w\cos p_0\) is \(r^{|t|}/d\); summing its AP copies gives the displayed difference. In our Fourier convention the elementary source-to-sink block consists of scalar coefficient \(A_k(t)\), temporal gamma coefficient \(B_k(t)\), and spatial gamma coefficients odd in spatial momentum. Recurrence on \(1\le t<N\) yields
\[
 A_k=(w-\cosh E)G_t,\qquad
 B_k=\tfrac12(G_{t-1}-G_{t+1})
    =\frac{\sinh E\,(r^t+r^{N-t})}{d(1+r^N)}.
\]
The exact identity \(\sinh^2E-(w-\cosh E)^2=v^2\ge0\) gives \(|A_k|<B_k\), strictly because of the **two AP images**, even when \(v=0\). At \(E=0\) these expressions are used by continuity (\(A_k=0,\ B_k=1/2\)); AP makes the temporal inverse regular at this limiting spatial mode. At identical spatial sites spatial-odd terms cancel on the full periodic mesh. The averaged \(A,B\) obey \(|A|<B\) and inversion of the temporal separation negates \(B\) but keeps \(A\). Hence
\[
 H_{\rm Pf}(0,t)=\frac{4\cdot3}{2}(A^2-B^2)<0.
\]
At the AP antipode \(t=N/2\), the same conclusion follows from \(A=0\) and \(B>0\). This is a cross reading between two actual local sources; it is not a claim that the full mass Hessian quadratic form has a negative eigenvalue.

## Opposite sign in the scalar kinetic contact

For the scalar lower form \(h+L_I\), any \(h>0\), the exact adjoint kinetic cross coefficient for the *same site projectors* is
\[
 H_{\rm kin}(0,t)=\big\|(h+L_I)^{-1}(0,t)\big\|_F^2>0
 \quad (1\le t<N/2).
\]
Indeed each spatial scalar AP temporal resolvent at such \(t\) is a positive multiple of \((r_{\rm kin}^t-r_{\rm kin}^{N-t})/(1+r_{\rm kin}^{N})\) with \(0<r_{\rm kin}<1\); no spatial oscillation is present at equal spatial coordinates. The same positivity holds for any positive-time heat annulus. To see it directly for the time factor, the AP heat from site zero is spatially even in the time coordinate and vanishes at the antipode. Restrict to the indices \(0,\ldots,N/2-1\), where the temporal adjacency has nonnegative entries, a doubled neighbor at zero, and a zero boundary value at \(N/2\). Its exponential is strictly positive between zero and each index for positive heat parameter by the length-\(t\) path term. The spatial ordinary heat return is positive, so every positive-time annulus with a positive scalar mass weight has a strictly positive entry and hence squared-norm cross coefficient.

At flat constant fields the original positive point mass is translation stationary, so it satisfies the scalar stationarity condition; the opposite sign remains on this native fixed-field test even there. Consequently neither a pointwise nonnegative scalar-to-Pf mass-contact transfer nor a positive scalar multiple as a lower bound valid separately for each linked cross coefficient can hold uniformly in the native fields and masses. Differencing or polarizing the scalar positive-Hessian inequality does not preserve a one-sided bound on cross coefficients. It remains possible to seek a whole quadratic-form or channel-specific signed comparison retaining the native spin/contact tape; this obstruction does not address gauge integration, the full original electric/magnetic supersymmetry source, or a score increase.

The standalone replay evaluates actual four-dimensional AP-Wilson Fourier coefficients at even \(N=4,6\) with multiple masses (including zero and \(m=\pm1/N\)), certifies strict source-contraction negativity by directed arithmetic, and confirms strictly positive scalar AP cross coefficients. It supplements the uniform analytic sign proof; it is not a substitute for it.
