# The native link-force cubic has an exact endpoint Fierz subtraction

The signed Haar substitution for the centered Wilson force exposes a
cubic Majorana mark. Its gauge-vector part has an exact two-difference
subtraction for an equal link-endpoint test; the Wilson scalar part
has one difference. The calculation is at the literal original
Grassmann integrand, so it needs neither a positive Pfaffian nor a
free-field reduction. No justified comparison with the interacting
Wronskian scale follows from difference counting alone.

Use the \(\nu\)-link from \(x\) to \(y=x+\hat\nu\), set
\(X=\lambda(x)\), \(Y=\operatorname{Ad}_{U_\nu(x)}\lambda(y)\)
in the common tail frame, and retain the literal AP sign in \(\lambda(y)\)
on the seam. Color is \(a\in\{1,2,3\}\).
Let \(C^T=-C\), \((C\gamma_\nu)^T=C\gamma_\nu\), and put
\[
 B_\nu^a(A,B)=\epsilon_{abc}A_b^T C\gamma_\nu B_c,\qquad
 B_*^a(A,B)=\epsilon_{abc}A_b^T C B_c.
\]
The derivative of the literal Majorana hopping action is a common
nonzero fixed normalization times \(B_\nu^a(X,Y)-rB_*^a(X,Y)\),
with an overall sign if the hopping convention is reversed:
indeed the reverse hopping with \(C(-\gamma_\nu-r)\) becomes
the forward hopping with \(C(\gamma_\nu-r)\) after Grassmann
transposition. Differentiating \(\operatorname{Ad}_{U_\nu}\) then
inserts the real adjoint color generator \(\epsilon_{abc}\) up
to that common sign. The bare mass term does not enter this
derivative. The same normalization and Wilson parameter must
be used throughout the Haar conversion, as in the native
joined clover force note.

Let \(T_\nu(A,B,P)=\sum_a B_\nu^a(A,B)\gamma_\nu P_a\) and
\(T_{\nu,*}(A,B,P)=\sum_a B_*^a(A,B)\gamma_\nu P_a\);
the spin row on the pin in both terms is the original \(\gamma_\nu\).
For literal commuting scalar tests \(h_x,h_y\) write
\[
 u=(X+Y)/2,\quad d=Y-X,\quad h_+=(h_x+h_y)/2,\quad
 h_\Delta=h_y-h_x,\quad P=(h_xX+h_yY)/2 .
\]
This pin comes from the two ends of the same link after shifting the
incoming part of the centered force by one site; transports disappear
from the color contraction because they act in the same adjoint
frame. On a fixed-time source one may take \(h\) supported on that
time. In particular \(h_\Delta\) on temporal links need not be small.
At the AP seam, if \(Y=s\,\operatorname{Ad}_{U_\nu}\lambda(y)\)
with the original hopping sign \(s=-1\), the site test on that
endpoint in this common frame is \(h_y=s\,h(y)\). Then \(h_yY\)
is the literal transported incoming pin, and \(h_yF_\nu(Y)
=h(y)F_\nu(\operatorname{Ad}_{U_\nu}\lambda(y))\), since the
Fierz cubic is odd. This is only the change to the signed
common frame, not a change of the original test.

Grassmann transposition and the color antisymmetry make \(T_\nu\)
symmetric in its first two argument slots and \(T_{\nu,*}\)
antisymmetric there. Thus the exact scalar remainder is
\[
 T_{\nu,*}(X,Y,P)
 =h_+T_{\nu,*}(u,d,u)+\frac{h_\Delta}{4}T_{\nu,*}(u,d,d).
\]
For the vector use the endpoint cubic
\(F_\nu(Z)=T_\nu(Z,Z,Z)\), and expand \(P=h_+u+h_\Delta d/4\).
The result, preserving all midpoint coefficients, is
\[
\begin{split}
 T_\nu(X,Y,P)-\tfrac12[h_x F_\nu(X)+h_yF_\nu(Y)]
 ={}&-\tfrac{h_+}{2}\{T_\nu(d,d,u)+T_\nu(u,d,d)\}\\
 &-\tfrac{h_\Delta}{2}T_\nu(u,d,u)
 -\tfrac{h_\Delta}{8}T_\nu(d,d,d).
\end{split}
\]
In four spacetime dimensions the sum \(\sum_\nu F_\nu(Z)\)
vanishes. One component proof is that the tensor
\(\sum_\nu (C\gamma_\nu)_{(ij}(\gamma_\nu)_{\alpha k)}\)
is zero. In the Euclidean Weyl representation take
\((\gamma_j)_{LR}=-i\sigma_j\), \((\gamma_j)_{RL}=i\sigma_j\),
\((\gamma_4)_{LR}=(\gamma_4)_{RL}=I_2\), \(C=\gamma_2\gamma_4\).
Only a mixed-chirality term with two spin inputs of the same
chirality can occur. Pauli completeness
\(\sum_j(\sigma_j)_{ab}(\sigma_j)_{cd}
=2\delta_{ad}\delta_{bc}-\delta_{ab}\delta_{cd}\)
makes it antisymmetric in those two inputs, and the
symmetrization kills it. The \(\epsilon_{abc}\) and the three
Grassmann factors symmetrize the spin inputs in \(F_\nu\).
The verifier independently expands this cancellation in the exterior
algebra of three four-component color rows, as well as the oriented
endpoint remainder with independent neighbor rows and unequal tests.

After summing the native centered force against the test \(h\),
each endpoint cubic for a given \(\nu\) appears at each site with
total weight \(h_x\) (including the incoming link at that site).
The same-site sum above therefore cancels exactly, without commuting
two different link holonomies. When \(h_\Delta=0\) on a particular
link, its leftover **vector** force has two genuine covariant
gluino differences. With unequal endpoint tests the explicit
single-difference term must remain. The Wilson scalar channel
likewise retains a generally nonzero one-difference term, including
for equal tests (the verifier checks this).

This identity applies to the gauge Wilson-force component after
signed Haar substitution inside the actual normalized disjoint
pairing with a fixed external reader. It does not replace the
literal derivative of any reader depending on the differentiated
link, the centered clover higher difference, the curvature
holonomy remainder, or the mass derivative of the normalization.
It is also not a pointwise suppression estimate for time-link
differences, a positive transfer bound, or a division by the
physical current determinant. A comparison at the signed Wronskian
scale still needs genuine normalized controls of these differences
and of the remaining Wilson and contact terms.
