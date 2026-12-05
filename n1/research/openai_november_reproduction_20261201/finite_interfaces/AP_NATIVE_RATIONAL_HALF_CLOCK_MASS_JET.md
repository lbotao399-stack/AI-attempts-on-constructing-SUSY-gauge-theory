# Rational half-clock AP kernel through the free bare mass zero

At any fixed spatial momentum of the original free Wilson kernel, put
\(w=4+m-\sum_i\cos p_i>0\), \(s^2=\sum_i\sin^2p_i\). The scalar factor \(H_t\) is the inverse of \(D-w(E+E^{-1})\) applied to the delta, \(D=1+w^2+s^2\), with the genuine antiperiodic temporal shift \(E\). Reflection implies \(H_{-t}=H_t\) and antiperiodicity \(H_{N-t}=-H_t\). At even \(N\) it follows that \(H_{N/2}=0\). Thus for \(R=N/2\), solve exactly the length-\(R\) tridiagonal system after division by \(w\):
\[
 T H=w^{-1}e_0,\quad A=2+\theta,\quad
 \theta=\frac{(w-1)^2+s^2}{w},\quad
 T_{jj}=A,\ T_{0,1}=-2,\ T_{j,j+1}=-1\ (j>0),\ T_{j,j-1}=-1 .
\]
Here \(R\ge2\); at \(R=1\) use its only diagonal entry. Extend by the two exact reflection rules; the missing semicircle recurrence is then automatic, retaining both physical AP arcs.

The uncanceled positive pivots are \(d_0=A\), \(d_1=A-2/A\), \(d_j=A-1/d_{j-1}\) thereafter, with \(d_0\ge2,\ d_1\ge3/2,\ d_j\ge1\). The right-hand side's elimination obeys \(b_0=1/w,\ b_j=b_{j-1}/d_{j-1}\); substitute back with upper coefficient \(2\) at row zero and \(1\) elsewhere. The physical \(\partial_m\) input is \(\theta'=1-(1+s^2)/w^2\), \(b_0'=-1/w^2\); dual interval propagation of this rational recurrence never differentiates a branch square root. It works at \(m=0,p=0\) without a special limiting solver: \(H_t=(R-t)/2,\ \partial_m H_t=-H_t\) there on \(0\le t<R\). This keeps the same AP inverse and scales only \(O(N)\) in temporal size per original spatial momentum, offering an alternative verified mass-jet kernel. No actual integrated Ward mass bracket is asserted here.

The exact rational verifier checks both the original full-clock AP difference equation and its differentiated equation after reconstruction, at \(m=0,\pm1/340\) and additional momentum-like \(w,s^2\) values. It also checks pivot positivity and the massless zero-spatial formulas.
Exact checks: 4786.