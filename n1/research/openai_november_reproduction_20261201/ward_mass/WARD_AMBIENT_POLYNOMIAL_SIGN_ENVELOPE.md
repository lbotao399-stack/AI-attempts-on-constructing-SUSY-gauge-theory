# An all-link polynomial sign certificate on the native Ward determinant scale

Fix the original lattice at \(\beta=4\log N\) and use all fundamental link Haar variables, not an admissible chart. Write \(x_p=\beta(1+\operatorname{tr}U_p/2)\in[0,x]\), \(x=8\log N\). Let \(p_k(t)=\sum_{j=0}^k t^j/j!\) and let \(\mu_k\) be the normalized positive polynomial law \(\prod_p p_k(x_p)dH\). The exact pure Wilson measure is the tilt by \(w=\prod_p e^{x_p}/p_k(x_p)\) after dropping an overall constant. If \(s=k+1>x\), the Poisson Chernoff bound gives \(1\le w\le B=(1-q)^{-6N^4}\) where \(q=e^{-x+s(1+\log(x/s))}\). Indeed the exponential tail is increasing in the Poisson mean on \([0,x]\). Writing \(h=w/\mathbf E_k w-1\), one has \(\|h\|_{2,k}\le r=(B-1)/(2\sqrt B)\). To prove this use \(\mathbf E(w-1)(B-w)\ge0\) then maximize \((B-u)(u-1)/u^2\) over \(u\in[1,B]\). For \(s\ge32\log N\) and \(N\ge36\), \(\log4>11/8\) gives \(q\le N^{-20}\), and \(r=\sinh(-3N^4\log(1-q))\le6N^{-16}\) (use \(-\log(1-q)\le 4q/3\) and \(\sinh v\le3v/2\) for \(0\le v\le1\)).

Collect **undivided original polynomial** real rows \(A=(c_1,c_2,\tau_1,\tau_2,b_1,b_2,p)\), with \(p\) the oriented Pfaffian. Use the source Grassmann cofactor form with the original arcs, clock, thermal signs, and contacts. There is no inverse or absolute Pfaffian in \(A\); when a divided reading has a pole only its undivided polynomial is used. Retain the native spatial normalization throughout, or divide by its fixed known factor after certification. Let \(a=\mathbf E_k A,\ C=\operatorname{Cov}_k(A)\). Then the exact native pure Wilson mean is \(a+d\), where
\[
 d\in C^{1/2}\{z:\ \|z\|\le r\}.
\]
Indeed \(v\cdot d=\mathbf E_k h[v\cdot(A-a)]\) and individual Cauchy bounds are the support function of precisely that ellipsoid, including singular \(C\).

For any real \(J=J^{\mathsf T}\) define \(g=C^{1/2}Ja\), \(H=C^{1/2}JC^{1/2}\). The exact pure-Wilson independent-history bilinear is \((a+d)^{\mathsf T}J(a+d)\). For any \(\lambda>0\) with \(\lambda I-H\succ0\), it has the one-sided upper bound
\[
 a^{\mathsf T}Ja+\lambda r^2+
  (Ja)^{\mathsf T}C(\lambda I-JC)^{-1}Ja.
\]
Complete the square in \(2g\cdot z+z^{\mathsf T}Hz\) and use \(\|z\|\le r\). Applying the same upper criterion to \(-J\) gives a lower bound. This formula can use only rational entries plus a rational spectral certificate; for example a crude rational sufficient condition on \(\lambda\) follows from any bound on \(\|C\|\|J\|\). No diagonalization of the true path integral is needed. Simpler absolute margin: \(2r\sqrt{a^{\mathsf T}JCJa}+r^2\sqrt{\operatorname{tr}[(JC)^2]}\).

For \(P=\det(\bar\tau,\bar b)\) and \(\widehat\delta=\det(\bar c,\bar\tau)\), choose the respective \(J\) with entries \(\pm1/2\) across the two column blocks. Their difference \(J_P-\kappa J_\delta\) tests the *same-mass* contrast directly on the same ellipsoid; no independent mass fits or per-entry determinant enclosure is required. Independently enclose the true orientation \(\mathbf E_Wp\) by \(a_p\pm r\sqrt{C_{pp}}\); the raw determinants become the original normalized ones after dividing by its square (and any fixed spatial normalization kept outside the polynomial rows). Directly comparing against zero needs only nonzero vacuum, but magnitude bounds use its actual interval.

The polynomial mean and covariance use compact Haar constants only: odd monomials in a single quaternion coordinate have integral zero, and
\[
 \int_{S^3}\prod_{i=0}^3 q_i^{2n_i}\,dH
 =\frac{\prod_i(2n_i-1)!!}{2^{\sum_i n_i}(1+\sum_i n_i)!}.
\]
Bounds on \(\beta\) supply outward intervals to these rational polynomial constructions. This is a finite admissible route to certify signs under the unrestricted original ensemble, rather than a computed sign: evaluating the needed native covariance and finding an adequate margin are still open. The degree bound costs \(O(\log N)\) per plaquette, not \(O(\log N)\) for the entire coupled lattice.

## A matched-mass slope can use the same ellipsoid

At fixed coupling concatenate the polynomial rows for two matched sea-and-valence masses before taking \(a,C\). The pure Wilson tilt \(h\) is **the same at both masses**, so the joint shift lies in one ellipsoid. It is not in general optimal to certify the two quotients separately. Let \(T_i\) and \(D_i\) denote the native *raw* numerator and determinant denominator at masses \(i=-,+\) (their common vacuum factors cancel in each quotient). Suppose the two \(D_i\) have the same already certified nonzero sign. To test whether \(T_+/D_+-T_-/D_->k\), use the quartic
\[
 Q=T_+D_--T_-D_+-k D_+D_-.
\]
For each quadratic \(F_i\) occurring in a product, take its nominal \(f_i=F_i(a)\), linear part \(l_i\cdot z\) and remainder \(z^T H_i z\), with \(l_i=2C^{1/2}J_i a,\ H_i=C^{1/2}J_i C^{1/2}\). For a product \(F_iF_j\), subtract its constant and **joint** linear part. The modulus that remains is bounded by
\[
 r^2\big(|f_i|\|H_j\|+|f_j|\|H_i\|+\|l_i\|\|l_j\|\big)
 +r^3(\|l_i\|\|H_j\|+\|l_j\|\|H_i\|)
 +r^4\|H_i\|\|H_j\|.
\]
Sum these remainder budgets with the absolute coefficients of \(Q\), but combine the linear vectors with the **signed** coefficients of \(Q\) before multiplying their resulting norm by \(r\). This follows by direct expansion and Cauchy at each degree. It keeps cross-mass covariance, permits cancellation of shared first-order fluctuations, and gives a rationally certifiable sufficiency test for the secant sign. It does not turn the finite paired RHMC panel into equilibrium moments or certify that the required denominator signs hold.
