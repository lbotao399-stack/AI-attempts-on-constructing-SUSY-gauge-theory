# Ordinary four-dimensional gauge and mixed gauge-spin computation of the nonzero second marked response component

December 28, 2026. This is an ordinary perturbative background-kernel calculation of the FIRST weak product coefficient between u and the already known first quantum output \(c_1=Q_1u/g^2\). Through the exact marked derivation it benchmarks the order-\(\hbar^2\) marked variation of u⋆u. It is NOT a raw Q2 coefficient of the selected actual lattice, and uses the declared ordinary relative EOM representative, not an assertion of an arbitrary physical contact transfer.

Primary conventions: LLC v2 immutable source 03cf6561b8a6c42e03b77ed6a5c686c1da0d7363 at f927e3492c1c8b730026041478fcc8ab62741a4a, exact corrected Appendix-A and marked Eq2.34; native frame and canonical conversion benchmark 37c14858fe822be588ceb002fb2cffb6d21a86d5; ordinary one-background gauge calculation of the first u-square product in the companion note. The independent exact formal marked two-loop derivation check previously gave the target component \(b_{1,+}b_{2,--}c^3_+\): \(m_1(c_1,u)=0\), \(m_1(u,c_1)/g=1/(384\pi^4)\), split into 1/512 and 1/1536 contributions. We now derive both using ordinary gauge and spin fluctuations, without using those numbers to fix signs or factors.

## 1. Fixed physical units and the precise target

Let \(n=(-i,-1,0,0)\), \(m=(0,0,i,-1)\) be the native lower dotted polarizations of the undotted plus row, \(\gamma_n=\sum n_\mu\gamma_\mu,\gamma_m=\sum m_\mu\gamma_\mu\). Let \(f=F_{++}^{\rm raw}\), \(U=\sum_a f_a^2\), and
\[
 H=\sum_b[(\partial_n f_b)X_{b,\dot-}-(\partial_m f_b)X_{b,\dot+}].
\]
Here \(H\) is the chosen ordinary relative classical EOM version of the derivative-current output. In target units \(f=8b\), \(X_{\dot a}=\rho_X\bar\lambda_{\dot a}=\rho_X\partial_{+\dot a}c/2\), and hence
\[
              u=U/64,\qquad c_1=H/(64\rho_X\pi^2).
\]
The target coefficient has output raw \((\partial_n f_1)(\partial_m^2 f_2)X_{3,\dot+}\). Its conversion to \(b_{1,+}b_{2,--}c^3_+\) is \(8\cdot8\cdot\rho_X/2=32\rho_X\). Combining the two input factors, an ordinary raw product coefficient for this target must be divided by \(128\pi^2\). All derivative directions are lower; dotted raising uses the inverse alternating form as in the exact spin frame. The result is a coefficient of the corresponding color invariant tensor completion, not a gauge-variant independent detector.

Compute the ordinary cross-root coefficient of \(U(x) H(0)\) via the normalized sphere average as x→0. At first weak g, leaving two gauge curvature letters and one spin from the two input fields permits a cross-root tree with one ordinary cubic gauge or gauge-spin vertex, plus the covariant endpoint completions. The pure gauge propagator background gives the first arm, the mixed gauge-spin Hessian the second. In the pure gauge arm the spin spectator has the selected color3; in the mixed arm it is the external spin left by the cubic interaction. Ordinary proper singleton corrections belong to the receiver/source normalization and are not declared part of a cross-root tree. The needed soft gauge and spin derivatives are taken in the same local Fock–Schwinger coordinate.

## 2. Harmonic background moments and exact sphere integrals

Let \(R=|x-y|^2\), \(L=-\log R/(16\pi^2)\), \(N=n\cdot(x-y)\), \(M=m\cdot(x-y)\). Let \(p_n,p_m\) be linear dual null forms satisfying \(p_n(n)=p_m(m)=1\), \(p_n(m)=p_m(n)=0\), with mutual null dual directions. For either p write \(X=p(x),Y=p(y)\). A single soft derivative in p or two equal soft derivatives have normalized local polynomials \(p(z)\) and \(p(z)^2/2\). Both are harmonic. The ordinary convolution moment
\[
 I_P=\int G_0(x-z)P(z)G_0(z-y)\,dz
\]
has singular part \(P_j(X,Y)L\), with
\[
 P_1=(X+Y)/2,\qquad P_2=(X^2+XY+Y^2)/6 .
 \tag{1}
\]
For the second identity, combine the two denominators using parameter t∈[0,1], shift z to \(t x+(1-t)y+w\). The w-linear part is odd; quadratic traceless harmonic part has zero angular integral. The \(-\log(t(1-t)R)/(16\pi^2)\) radial singular term gives the displayed Pj from \(\int t^2=1/3\) and \(2\int t(1-t)=1/3\). The additional log-t coefficient is a polynomial of degree j, killed by the three derivatives used below. Smooth infrared subtractions produce no surviving singular coefficient under the stated target Taylor/sphere projection. This is an ordinary local singular moment, not a global periodic background.

On the unit sphere, \(\langle x_\mu x_\nu\rangle=\delta_{\mu\nu}/4\) and
\(\langle x_\mu x_\nu x_\rho x_\sigma\rangle=(\delta_{\mu\nu}\delta_{\rho\sigma}+\delta_{\mu\rho}\delta_{\nu\sigma}+\delta_{\mu\sigma}\delta_{\nu\rho})/24\). In the above null directions this means
\[
 \langle N p_n\rangle=1/4,\quad
 \langle M^2p_m^2\rangle=1/12,\quad
 \langle NM p_n p_m\rangle=1/24 .
 \tag{2}
\]
No singular null-plane contour is used; these are normalized ordinary SO4 sphere averages, equal to the normalized BM angular measure.

## 3. Gauge-gauge hard path

The companion ordinary gauge calculation gave
\[
 \langle\delta f_a(x)\delta f_b(y)\rangle
   =4g\epsilon_{acb}
     (\partial_{x,n}\partial_{y,m}-\partial_{x,m}\partial_{y,n}) I_{f_c}.
 \tag{3}
\]
The orbital and endpoint free-vector pieces vanish because n,m span an isotropic plane. For the current product H at y=0 the desired X3,+ arises only from its \(-\partial_{y,m} f_3 X_{3,+}\) term. The root U(x) has two choices of hard curvature (not four: H has one curvature slot). Thus multiply the third derivative of I in (3) by \(-2(4g)\epsilon_{ac3}\), whose product with the log coefficient \(-1/(16\pi^2)\) is \(+g\epsilon_{ac3}/(2\pi^2)\).

There are exactly two relevant allocations of the remaining derivative gauge jets for this target.

**A.** background color c=1 with one n derivative, surviving U spectator a=2 with two m derivatives. Insert P1 from (1) with p=p_n, and spectator \(p_m(x)^2/2\). The differential operator is
\(\mathcal L=\partial_{x,n}\partial_{y,m}^2-\partial_{x,m}\partial_{y,n}\partial_{y,m}\).
Since the directions n,m are mutually null, all second derivatives of R in these directions vanish. Leibniz on \(P_1\log R\) gives cancellation of the terms with every derivative on log R, and the remaining two terms at y=0 are
\[
   \tfrac12\partial_{y,m}^2\log R-
   \tfrac12\partial_{x,m}\partial_{y,m}\log R
   =-4M^2/R^2 .
\]
Multiply \(p_m^2/2\) and average: \(-2/12=-1/6\). Color \(\epsilon_{213}=-1\), so this contributes \(+g/(12\pi^2)\) raw.

**B.** background color c=2 with two m derivatives, surviving U spectator a=1 with one n derivative. Insert P2 with p=p_m and spectator \(p_n(x)\). At y=0 the requisite derivatives are \(P_{y,m}=p_m/6,\ P_{x,m}=p_m/3,\ P_{y,m\,y,m}=1/3,\ P_{x,m\,y,m}=1/6\). Terms with all derivatives on log cancel as above. The cross group is
\[
 2(P_{y,m})\,\partial_{x,n}\partial_{y,m}\log R
 -(P_{x,m})\,\partial_{y,n}\partial_{y,m}\log R
 -(P_{y,m})\,\partial_{x,m}\partial_{y,n}\log R
 =2p_m NM/R^2 .
\]
The remaining group is
\[
 \tfrac13\partial_{x,n}\log R-\tfrac16\partial_{y,n}\log R=N/R .
\]
Average with spectator p_n: \(2/24+1/4=1/3\). Color \(\epsilon_{123}=+1\), so raw \(+g/(6\pi^2)\).

Sum this arm \(g/(4\pi^2)\) raw. Normalize as §1 to get
\[
 \boxed{\ [b_{1,+}b_{2,--}c^3_+]\ m^{\rm ord}_{1,gg}(u,c_1)
                       = \frac{g}{512\pi^4}.\ }\tag{4}
\]
The computation uses the literal ordinary background covariance, derivative factorials and sphere moments, independently of the formal LLC marked formula.

## 4. Mixed gauge-spin hard path, with the ordered Majorana sign

Use the canonical Euclidean Majorana positive exponent \(\frac12\lambda^T C\slashed D\lambda\), \(\slashed D=\gamma_\nu(\partial_\nu+g\,{\rm ad}A_\nu)\); its ordered canonical free spin covariance is
\(S(y-z)=\gamma^\rho \partial_{y,\rho}G_0(y-z) C^{-1}\).
Indeed the Grassmann covariance is minus the inverse skew matrix for this positive exponent, hence Fourier \(+i\slashed p C^{-1}/p^2\). This matches the native reflected covariance after Xraw=√2λ. Cγ is symmetric and adjoint color antisymmetric, so splitting the interaction with one external spin \(\lambda_c\) and one hard spin \(\chi_b\) gives
\[
              g\epsilon_{cab}\lambda_c^T C\gamma_\nu\chi_b A_\nu^a .
\]
The ordering in \(U(x)H(y)\) has the hard spin before this vertex. To contract \(\chi_b(y)\) with the vertex hard \(\chi_b(z)\), move the external odd λ_c past that hard spin once; this yields the essential minus. The surviving external spin is then in the original last spin position of the polynomial. Contracting with the symmetric \(C\gamma_\nu\) cancels \(C^{-1}C\) in the kernel. Raw conversions \(a_\nu=2A_\nu\) and \(X=\sqrt2\lambda\) give the mixed raw covariance
\[
 \langle a_\nu^a(x)X_\alpha^b(y)\rangle_{\text{external }X}
 =-2g\epsilon_{cab}\int G_0(x-z)
       (\gamma^\rho\gamma_\nu)_{\alpha i}
       \partial_{y,\rho}G_0(y-z) X_c^i(z)\,dz .
 \tag{5}
\]
The factor2 is the remaining raw gauge conversion; the spin factor √2 cancels between the output external X and the input X. The exponent's Majorana half has already been canceled by choosing either soft leg, not retained as a second extra divisor. No additional Grassmann crossing occurs with the even curvature spectators.

For the target, the H spectator at y must be the derivative \(\partial_n f_1\) (the other target derivative is of order two, impossible at the fixed undifferentiated spectator position). Its hard spin is therefore dotted−, with sign PLUS in H. The U spectator color2 has two m derivatives via Taylor; the soft external spin is color3 dotted+ and no further derivative. Thus take constant background X in (5). Curl in x gives
\[
 2g\epsilon_{321}(\gamma^\rho\gamma_m L_{n\rho}-
                         \gamma^\rho\gamma_n L_{m\rho})_{\dot-,\dot+}X_{3,+}.
\]
Here \(\partial_y=-\partial_x\) on L accounts for the displayed sign. The logarithm Hessian is
\(L_{n\rho}=-(n_\rho/R-2N(x-y)_\rho/R^2)/(8\pi^2)\).
The explicit native gamma blocks of n,m are
\[
 (\gamma_n)_{LR}=\begin{pmatrix}0&0\\-2&0\end{pmatrix},\
 (\gamma_n)_{RL}=\begin{pmatrix}0&0\\2&0\end{pmatrix},\
 (\gamma_m)_{LR}=\begin{pmatrix}0&0\\0&-2\end{pmatrix},\
 (\gamma_m)_{RL}=\begin{pmatrix}-2&0\\0&0\end{pmatrix}.
\]
Consequently on the indicated dotted component
\[
 [\gamma_n,\gamma_m]_{\dot-,\dot+}=0,\quad
 (\slashed{x}\gamma_m)_{\dot-,\dot+}=0,\quad
 (\slashed{x}\gamma_n)_{\dot-,\dot+}=2M .
\]
The entire mixed-curvature-spin line in this component is therefore
\[
                -\frac g{\pi^2}\epsilon_{321}\frac{M^2}{R^2}
                  X_{3,+}=+\frac g{\pi^2}\frac{M^2}{R^2}X_{3,+}.
\]
Two choices of the hard curvature slot at the U root, and its remaining soft expansion \(p_m^2/2\), yield raw coefficient \(2(g/\pi^2)(1/2)(1/12)=g/(12\pi^2)\). Normalize as §1:
\[
 \boxed{\ [b_{1,+}b_{2,--}c^3_+]\ m^{\rm ord}_{1,gX}(u,c_1)
                  =\frac{g}{1536\pi^4}.\ }\tag{6}
\]
This determines the independent mixed sign and the exact smaller contribution.

## 5. Combined ordinary target and scope

Adding (4),(6) gives \(g/(384\pi^4)\). For the reverse marked ordering with H at x and U fixed at y, every connected cross-root tree in this field-count channel leaves an undifferentiated curvature spectator of the U at the origin. Both target curvature letters are differentiated. The reverse coefficient is zero. The one-background gauge and mixed spin cross-tree topologies exhaust this particular 3-external-letter first-weak component, apart from the individual source/receiver completions and relative EOM contacts; a ghost cubic cannot supply the spin output without additional vertices, and no extra ordinary quartic occurs at this order. The result agrees with the exact independent LLC two-loop marked derivation check without using its color/slot amplitudes to fix the ordinary calculation.

Important binding: H used here is the relative classical EOM representative \(\partial f\,X\). The actual physical descendant is a derivative of the complete current. Conversion to H in the full interacting physical source must retain the full covariant fermion equation and its associated original contact terms; free on-shell equivalence alone does not give that conversion at this weak order. Nor is the original actual complete recipient normalization for two-derivative gauge and odd derivative-spin jets implied by this ordinary diagram. The first marked coefficient of the nonclosed representative u is not automatically the geometric cohomology product established for genuine q-closed physical inputs. For an actual selected-lattice match use the original complete same-source weak1 coefficient matrix and EOM/contact comparison, the elementary relative o(g) rate and actual input normalization terms of the minimal second-marked assay; only then (2) there transfers this benchmark to the physical marked weak3 action. Raw Q2(u²) additionally requires both actual product-correction cochains. No d2 survivor, all-order equality, physical scalar condensate or score is claimed.
