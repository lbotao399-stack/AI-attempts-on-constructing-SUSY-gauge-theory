# All diagonal Ward clocks can agree while the determinant orientations differ

This is an information bound in the native **positive thermal spectral class**, not a claim that either comparator is realized by the Wilson gauge integral. Keep both original AP thermal orientations and the two-spin real coherent adjunction of [the folded Ward identity](WARD_HEAVY_FOLDED_JOINT_SIGN_CERTIFICATE.md). Earlier countermodels kept derivative data fixed by changing central spectral mass. Here the two models have the **same four full diagonal functions at every clock**, with the same vacuum and a strictly nonzero transfer gap on every marked transition. They still have opposite signs of the denominator \(\widehat\delta\), while both numerators \(P\) are strictly negative.

## Exact two-arc construction

Take \(N=36,t=12\), \(q=1/2,\ s=1023/1024,\ r=q^{N-2t},\ r_s=s^{N-2t}\). All four are positive, and \(q,s<1\). Let
\[
 F_+=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
 F_-=\begin{pmatrix}5/16&-5/2\\-5/2&20\end{pmatrix},\qquad
 H_\eta=3\begin{pmatrix}1&\eta\\\eta&1\end{pmatrix},\quad \eta=\pm1.
\]
They are all positive rank-one Grams. At each integer clock \(k\) define the real \(E,B\) source matrix
\[
 G^{(\eta)}_\sigma(k)=
 q^{k-t}F_\sigma+r q^{t-k}F_{-\sigma}
 +\frac{s^{k-t}+r_s s^{t-k}}{1+r_s}H_\eta .
\]
This is a sum of two genuine paired thermal bands. The first pair of forward spin weights uses \(F_\sigma\) and its reverse uses \(F_{-\sigma}\). The second band gives equal \(H_\eta\) on both forward spin labels. Consequently \(G^{(\eta)}_\sigma(k)=G^{(\eta)}_{-\sigma}(N-k)\), including off-diagonal adjunction. A finite transfer realizes this by separate even/odd state pairs for the two gaps and the two forward spin labels, with eigenvalue ratios \(q\) and \(s\). On each pair choose real \(E,B\) transition amplitudes whose Gram is the listed forward weight after the common thermal normalization; assign the reverse entries by coherent adjunction. The vacuum and spectrum are the same on both models because only a source relative sign changes. All other source entries can be zero. No equal-energy source transition or singular transfer is used.

The four diagonals are independent of \(\eta\) for all \(0\le k\le N\). They determine the difference \(\Delta_\sigma=G_{\sigma,EE}-G_{\sigma,BB}\) and its centered slope exactly, but not the full-current norm \(p_\sigma=(1,1)G_\sigma(1,1)^\mathsf T\). The second band adds zero to this latter norm for \(\eta=-1\), and adds a positive weight for \(\eta=1\). In particular, \(p_\sigma(t)\) receives an addition of 12 for \(\eta=1\).

## Ward consequence

Denote the centered derivative at \(t\) by \(\partial\), put \(q_\sigma=-\partial p_\sigma,\ D_+=-\partial\Delta_+,\ D_-=\partial\Delta_-\), and evaluate in common signed-vacuum-normalized units. With exactly the [original source ordering](WARD_HEAVY_FOLDED_JOINT_SIGN_CERTIFICATE.md),
\[
 P=-q_+D_--q_-D_+,\qquad
 \delta=p_-(q_++D_+)+p_+(q_--D_-),\quad\delta=\widehat{\delta}/Z_N^2 .
\]
The [rational replay](check_ward_heavy_diagonal_orientation_nogo.mjs) verifies \(P<-19\) in both models, \(\delta>19\) for \(\eta=-1\), and \(\delta<-1\) for \(\eta=1\). Approximate pairs \((P,\delta)\) are \((-19.6875,19.6875)\) and \((-19.6886,-1.6795)\). Partition and source norm units are identical in the comparison. This shows why even exact full temporal tomography of **only** the \(EE,BB\) projections cannot, with thermal positivity and coherent reversal alone, determine the sign of the physical orientation. It does not say the interacting currents resemble this countermodel, or preclude stronger dynamical/polarization hypotheses under which the diagonals suffice. The existing additional central balance or a true mixed \(E,B\) constraint addresses a genuinely distinct information gap.
