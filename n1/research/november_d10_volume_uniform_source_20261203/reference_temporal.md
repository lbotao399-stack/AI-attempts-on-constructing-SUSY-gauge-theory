# Scalar calibration when only the thermal period changes

Fix the spatial torus, spacing \(a\), gauge coupling and bare mass, and change the temporal extent from \(n\) to \(n'\ge n\). The same positive physical transfer \(T=T_m\) gives the original Wilson–Majorana AP partition \(Z_n=\mathrm{Tr}\,T^n\). All traces are on the Gauss-invariant Hilbert space. Put \(V_s=\prod_i N_i\), \(x=1+m\), and let \(L\) be the bounded relative homogeneous mass insertion defined by \(T'=T^{1/2}L T^{1/2}\), with \(0\le L\le 6V_s/x\). This follows from the original homogeneous slice mass comparison by differentiation in quadratic form. It avoids a bounded-inverse assumption on \(T\). Equivalently, in the polar representation of the scalar contact calculation \(L=U^*{\rm d}\Gamma((B^{-1})^{\mathsf T})U\), where \(B=x+W_s\) and the complementary Fock coordinates count holes. Differentiating the finite trace of the ordered product and using cyclicity gives the actual volume-normalized additive mass slope
\[
 \sigma_n=V_s^{-1}\mathrm{Tr}\,\rho_n L,\qquad
 \rho_n=T^n/Z_n .
\]
The factor \(n\) from differentiation cancels the temporal site count. The normalized ordinary trace implements the AP closure and keeps every sign of the underlying gauge-field Pfaffian. [Signed mass transfer](../stage45_curved_20261124/mass/wilson_mass_normalization.md) · [Physical polar representation and equal-slice contact](scalar_excess.md).

### What a thermal replica must control

For integer \(q\ge1\), \(\rho_{qn}=\rho_n^q/\mathrm{Tr}\rho_n^q\), hence exactly
\[
 \sigma_{qn}-\sigma_n
 =\frac{\mathrm{Tr}[L(\rho_n^q/\mathrm{Tr}\rho_n^q-\rho_n)]}{V_s}
 =\frac{\partial_m\log\mathrm{Tr}\rho_n^q}{qnV_s}.
 \tag{1}
\]
The derivative holds \(q,n\) and the spatial regulator fixed. For any \(n'\ge n\), group the nonzero transfer eigenvalues \(\lambda\) by their full eigenspaces, of dimensions \(d_\lambda\), and write \(\ell_\lambda=\mathrm{Tr}(P_\lambda L)/d_\lambda\). Let \(\lambda_0=\|T\|>0\) and put \(r_\lambda=(\lambda/\lambda_0)^{n'-n}\). With \(p_\lambda=d_\lambda\lambda^n/Z_n\),
\[
 V_s(\sigma_{n'}-\sigma_n)=
 \frac{\operatorname{Cov}_{p}(\ell_\lambda,r_\lambda)}
      {\mathbb E_{p}r_\lambda}.
 \tag{2}
\]
This only uses the diagonal blocks of the actual mass insertion and remains valid at degenerate eigenvalues without differentiating eigenvectors. For finite \(a\) the top eigenvalue has finite multiplicity since the transfer is positive compact. In particular, a sufficient reference-period estimate is
\[
 H_n=\frac1{d_{\lambda_0}}\sum_{\lambda<\lambda_0}
      d_\lambda(\lambda/\lambda_0)^n\,
      |\ell_\lambda-\ell_{\lambda_0}|.
 \qquad
 |\sigma_{n'}-\sigma_n|\le 2H_n/V_s .
 \tag{3}
\]
Indeed \(|V_s\sigma_k-\ell_{\lambda_0}|\le H_n\) for both \(k=n,n'\) after bounding the partition from below by the top eigenspace. At fixed physical spatial lengths \(V_s=a^{-3}\prod_i L_i^{\rm phys}\). Thus a bound \(H_n\le C\prod_i L_i^{\rm phys}\), uniform at \(n=P_*/a\), suffices for the required \(O(a^3)\) absolute slope change as the temporal period grows. This prices *excess marked occupation*, rather than just the unmarked count of low-energy states. It is a sufficient test; cancellations in (2) can be stronger.

The same calculation applies to the equal-slice coefficient \(\kappa_n=c_n/x^2\), with the bounded mark \(U^*{\rm d}\Gamma((xB^{-1}-x^2 B^{-2})^{\mathsf T})U/x^2\) in place of \(L\), since \(c_n=E_n(1,1)/V_s\). Each one-particle eigenvalue of the mark before the \(x^{-2}\) is \(u(1-u)\le1/4\), \(u=x/(x+w)\). Formula (2) charges its own diagonal blocks. This second mark needs only \(O(a^2)\) precision. Equations (1)–(3) compare temporal lengths on the **same spatial transfer**; changes of spatial periods require a further estimate.

### An extensive mass mark with a finite physical gap

The following independent transfer countermodel isolates a limitation of pressure and unmarked spectral information. For each \(n=P_*/a\) take a two-dimensional positive transfer family on the spatial sites with local mass coordinates \(x_y=1+m_y>0\):
\[
 T(\{x_y\})=\operatorname{diag}
 \left(\prod_y x_y^5,\quad 2^{-1/n}\prod_y x_y^6\right).
\]
The transfer is held fixed when its trace power is changed from \(n\) to \(2n\). Its coefficients are nonnegative, it is translation invariant, its scalar pressure is convex in homogeneous \(\log x\), and the two-phase ordinary thermal trace retains every available local mass coefficient, including saturation at degree six. Its two phases do not represent the Wilson gauge and Majorana fields.

At the reference mass \(m=0\) the physical energy gap is \(\log 2/P_*\), the thermal state has only two eigenvalues, and its partition correction to the top-state pressure is \(\log(3/2)/(nV_s)\). In particular that correction is \(O(a^4)\) at fixed physical periods. For \(n,2n\) the second-state probabilities are \(1/3,1/5\) respectively. The per-site mass slopes of the phases are 5 and 6, so \(\sigma_{2n}-\sigma_n=-2/15\) at every cutoff. This occurs even though the pressure correction is at most \(\log 2/(nV_s)\) at *every* homogeneous \(x>0\) (normalize by the larger eigenvalue at that mass). Thus an \(O(a^4)\) finite-size pressure estimate on a real mass interval, finite state count, a positive physical gap at the measured mass and the local mass coefficient cap still allow an \(O(1)\) reference-period slope difference. In this example the mass gap crosses at another mass; no gap uniform on a fixed mass neighborhood is asserted.

The project's actual \(\log Z/V\) estimate on physical-seam cubic boxes is \(O(1/N+\log(2+\beta)/N^4)\), and its integrated-in-mass slope bound uses convex secants. Its \(O(\beta^{-1/8}+\sqrt{\epsilon_N})\) finite comparison with the free slope in the stated high-stiffness range still has a slower rate than \(a^3\) on logarithmic coupling sequences at fixed physical period. These prior estimates do not pay (2) on a prescribed Ward trajectory. The two-phase countermodel tests the inference from those types of bounds; it is not a counterexample to the actual signed four-dimensional theory. [PR #268, signed thermal pressure, (1)–(5) and finite signed scalar estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_thermal_pressure_limit.md).

### A gap throughout the mass interval still allows the same obstruction

A rank-two modification eliminates the level crossing in the first example. Write \(r=2^{-1/n}\), \(d=(1-r)/(1+r)\), \(k=3/5\), \(c=(1-kd)/(1+kd)\), and \(s^2=(1-k^2)d^2/(1-k^2d^2)\). Choose two real unit vectors whose inner product is \(s>0\) and let \(A,B\) be their rank-one orthogonal projections. Use
\[
 T(\{x_y\})=\left(\prod_y x_y^5\right)A+
                 c\left(\prod_y x_y^6\right)B .
\]
This transfer is strictly positive at every positive mass coordinate. Each local source degree stays at most six, with nonnegative coefficients in the multi-time positive-mass expansion since every trace word of these two projections is a product of nonnegative overlaps. At homogeneous \(x\), set \(y=c x^{V_s}\) and \(D^2=(1-y)^2+4ys^2\). The eigenvalues have the common factor \(x^{5V_s}\) and remaining factors \((1+y\pm D)/2\). Their ratio satisfies
\[
 \frac1a\log(\lambda_+/\lambda_-)
 =\frac{2}{a}\operatorname{arctanh}\frac{D}{1+y}
 \ge \frac{2s}{a}\ge\frac{8}{15P_*}\qquad(x>0).
\]
Indeed \(D^2-s^2(1+y)^2=(1-s^2)(1-y)^2\ge0\), \(s\ge4d/5\), and \(nd=n\tanh(\log 2/(2n))\ge\tanh(\log 2/2)=1/3\). The bulk-to-finite pressure error after subtracting the top eigenvalue remains bounded by \(\log2/(n V_s)\), uniformly in \(x\).

At \(x=1\), \(D=d(1+c)\), \(\lambda_-/\lambda_+=r\), and \(1-c=kD\). Direct differentiation gives \(y\partial_y\log(\lambda_+/\lambda_-)=(y-1)/D\); for example differentiate \(\cosh(\tfrac12\log(\lambda_+/\lambda_-))=(1+y)/(2\sqrt{y(1-s^2)})\). The mass mark split per site is consequently \((\ell_+-\ell_-)/V_s=-k\). As before the lower-level probabilities at \(n\) and \(2n\) are \(1/3\) and \(1/5\), so \(\sigma_{2n}-\sigma_n=-2k/15=-2/25\) exactly. A uniform physical gap throughout the mass interval controls unmarked weights while the mass mark in this example still distinguishes two states by order \(V_s\). This refinement concerns the hypotheses from which one might attempt to deduce a bound on the actual SYM marked thermal trace.
