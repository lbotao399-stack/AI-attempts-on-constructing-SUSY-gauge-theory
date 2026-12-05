# Why the full bare-mass auxiliary pressure cannot certify the original width comparison

Here \(W\) is the original AP adjoint Wilson donor at overlap parameter 1, on any admitted gauge history with a gapped donor:
\[
 W=3I-\sum_{\mu=0}^3\left(P^-_\mu T_\mu+P^+_\mu T_\mu^\dagger\right),\quad
 P^\pm_\mu=(1\pm\gamma_\mu)/2 .
\]
The \(T_\mu\) are genuine gauge shifts, including AP signs. Spin and color/link transport commute, so each summand in parentheses (one fixed direction) is unitary and \(\|W\|\le7\). With \(d=12N^4\), for the native \(N\ge36\) all eight nearest-neighbor off-diagonal blocks in every row are distinct. Their unit norm in spin/color Frobenius units gives the exact identity \(\|W-W^\dagger\|_{\rm HS}^2=8d\). Wilson gauge curvature does not enter this identity. More precisely \(W-W^\dagger=\sum_\mu\gamma_\mu(T_\mu-T_\mu^\dagger)\), so there are no off-diagonal interference terms.

Let \(V=W|W|^{-1}\), which is unitary by the original donor gap, and \(D=(1+V)/2\). Since
\[
 W-W^\dagger=(V-I)|W|-|W|(V^\dagger-I),\qquad
 {\rm Tr}(I-D^\dagger D)=\tfrac14\|V-I\|_{\rm HS}^2,
\]
it follows **for every admitted field** that
\[
 {\rm Tr}(I-D^\dagger D)\ge d/98 .
\]
This is not an approximation by the trivial gauge history.

Use the physical \(D_m=m+(1-m)D\), \(0<m\le1\), with the same AP charge orientation and same underlying gauge weight \(w\) at both masses, and \(Z_m=\int w\,p(D_m)\), \(Z_0>0\). Normal GW gives \(D_m^\dagger D_m=m^2+(1-m^2)D^\dagger D\). On a nonsingular field with singular values \(\sigma_i\), positive oriented Pfaffians satisfy
\[
 \log[p(D_m)/p(D)]
 =\tfrac14\sum_i \log\left[1+m^2(1-\sigma_i^2)/\sigma_i^2\right]
 \ge \tfrac{m^2}{4}{\rm Tr}(I-D^\dagger D).
\]
The scalar bound is \(\log(1+x)\ge x/(1+x)\) and the denominator \(\sigma_i^2+m^2(1-\sigma_i^2)\le1\). Fields with massless Pf zero satisfy the corresponding undivided inequality trivially since the original massive Pf is nonnegative. Thus
\[
 R_m=Z_m/Z_0\ge\exp[(3/98)N^4m^2]
\]
in the original gauge law, with no asserted energy or gap statistics for the overlap inverse.

In particular \(\inf_{0<m\le1} R_m/m^2\ge (3e/98)N^4\). At actual width scale \(u\asymp N^{-1}\) and \(\beta=4\log N\) the previously available **upper-bound expression** \(C u R_m/(m^2\beta)\) cannot be made small by optimizing \(m\). This does not lower-bound the actual Ward error. It rules out that specific full bare-mass pressure majorant as a vanishing bound, and motivates same-history finite-rank width/source pressure or a separately justified hard/soft subtraction. No sign or score credit.
