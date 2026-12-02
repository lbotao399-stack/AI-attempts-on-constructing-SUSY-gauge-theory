# Uniform halo localization for the full low heavy Wilson subspace

Take the original unitary covariant shifts, AP seam and heavy mass convention of [the pinned heavy admissibility proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2c176c5f0366f673052eabea30a6cc0397d39f59/n1/research/november_b08_ward_sign_20261202/heavy_admissible_supplier.md). Let \(P\) select spin/color entries on a six-link halo of vertices of plaquettes whose adjoint chord exceeds \(1/120\). In the exact \(D_W(-1)^\dagger D_W(-1)\) expansion each elementary shift commutator splits into its adjoint plaquette multiplier on good and bad locations followed by a unitary product of shifts. The good part of each of the six paired-direction error groups costs at most \(5/120\); each bad contribution is supported by the halo on both input and output because the surrounding shifts have finite length inside it. With the positive paired squares retained, this gives
\[
 K:=D_W(-1)^\dagger D_W(-1)\succeq(3/4)I-60P.
\]
There is no assumption on the number of bad plaquettes. Equivalently one can use the proof below starting from this localized inequality as input.

For \(D=D_W(-1/2)=D_W(-1)+(1/2)I\), Young's inequality with \(\eta=1/\sqrt3\) gives
\[
 H=D^\dagger D\succeq (1-\eta)K-(\eta^{-1}-1)I/4
   \succeq g^2 I-C P,\quad
 g=(\sqrt3-1)/2,\quad C=60(1-1/\sqrt3).
\]
Thus the singular subspace below \(g\) has dimension at most \(\operatorname{rank}P\) by min–max (including exact kernels). There is a whole-subspace spatial localization statement, not just a rank count. Fix \(\lambda_*<g^2\) and let \(E=1_{[0,\lambda_*]}(H)\). Put \(L_+=H+C P\succeq g^2 I\). Differentiating \(e^{-t L_+}E e^{tH}E\) and using spectral separation gives the exact Sylvester representation
\[
 E=\int_0^\infty e^{-tL_+}\,C P E\, e^{tH}E\,dt.
\]
If the halo is empty, \(E=0\). Otherwise let \(W_\alpha\) act by multiplication by \(e^{\alpha\,\operatorname{dist}(x,\operatorname{halo})}\), so \(W_\alpha P=P\). The finite-range \(H\) has uniform degree and hopping norms; the norm of \(W_\alpha L_+W_\alpha^{-1}-L_+\) is at most \(C_1(e^{2\alpha}-1)\) by the row and column sums (only the range-two \(H\) terms contribute). Choose \(\alpha>0\) with this at most \((g^2-\lambda_*)/2\), independent of volume and background. The real part of the conjugated operator then exceeds \((g^2+\lambda_*)I/2\), giving the semigroup norm bound by direct differentiation of its squared vector norms. The Sylvester integral yields
\[
 \|W_\alpha E\|\le\frac{2C}{g^2-\lambda_*}\|PE\|,\qquad
 \|1_{\{\mathrm{dist}\ge r\}}E\|\le
 \frac{2C}{g^2-\lambda_*}e^{-\alpha r}.
\]
These are operator-norm estimates for the complete low subspace; there is no multiplication by its rank in the norm bound. They use no inverse of the original \(D\) and remain valid at its exact kernels. They do not give a signed or current-weighted prevalence estimate for large halos, distinguish homological components, or determine the Ward sign.


Since \(E=E^2\), the bound also gives \(\|E(x,y)\|\le[2C/(g^2-\lambda_*)]^2 e^{-\alpha(d(x)+d(y))}\), with \(d\) distance to the halo. For the \(\gamma_5\)-Hermitian Wilson operator, \(B=\gamma_5D\) is Hermitian and \(B^2=H\); spectral clipping below \(\sqrt{\lambda_*}\) changes \(D\) by a rank-\(\operatorname{rank}P\) perturbation supported through these weighted low modes. A sign-preserving nonzero clipping with magnitude \(\sqrt{\lambda_*}\) has operator difference at most \(\sqrt{\lambda_*}\); at zero an arbitrary spectral clip does not by itself fix Majorana symmetry or Pfaffian orientation.
