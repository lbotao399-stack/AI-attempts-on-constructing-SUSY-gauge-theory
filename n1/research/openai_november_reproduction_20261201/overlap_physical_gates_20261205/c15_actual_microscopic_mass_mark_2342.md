# Native later-block microscopic mass mark is not controlled by the retained inverse alone

In the original fixed-field AP Gaussian block let \(A(m)=D_m+c^{-1}B^\dagger B\), \(D_m=D+m(I-D)\), \(D_c(m)=c^{-1}I-c^{-2}BA(m)^{-1}B^\dagger\), and \(W=c^{-1}A(0)^{-1}B^\dagger\). On pivot-invertible fields keep the actual \(I-D\) mass vertex. The exact derivative is
\[
 \dot D_c(0)=c^{-2}BA^{-1}(I-D)A^{-1}B^\dagger.
\]
Using \(\gamma\)-Hermiticity and the verified \(\Gamma_f W=W\Gamma_c\), one gets
\[
 \gamma_c\dot D_c(0)=W^\dagger\gamma_f(I-D)W
 =\tfrac12\big(W^\dagger\gamma_fW+W^\dagger W\Gamma_c\big).
\]
On \(v\) of exact \(\Gamma_c\) chirality \(s=\pm1\), its quadratic form is \(s\|P_s^{\mathrm{fine}\ \gamma_f} Wv\|^2\). This is an exact sign in the specified chiral contraction and shows precisely why the unmarked compression \(BA^{-1}B^\dagger\) alone does not control the magnitude: the other quantity is the full fine prolongation of the retained source. The formula is for the conditional fixed-field quadratic block, not for a gauge-integrated mass derivative with Pf or source contacts discarded.

## Exact finite algebra obstruction to a retained-only argument

Take two spin and two real flavor directions, \(J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\), \(\gamma=\sigma_3\otimes I\), \(C=J\otimes I\), \(P=I\otimes\operatorname{diag}(1,0)\) and
\[
 D=aI+\sqrt{a(1-a)}\,\sigma_1\otimes J,\qquad 0<a<1.
\]
Then \(D^\dagger=\gamma D\gamma\), \(\Re D=D^\dagger D\) and \(CD\) is skew. Use the same physical family \(D_m\), write \(d=a+(1-a)m\), and let Q be the flavor-one coisometry. Explicit two-by-two Schur inversion gives
\[
 M(m)=Q(D_m+\alpha P)^{-1}Q^\dagger
 = {d\over a+(1-a)m^2+\alpha d}\,I_2.
\]
Thus \(M(0)=(1+\alpha)^{-1}I_2\) but \(M'(0)=(1-a)/[a(1+\alpha)^2]\,I_2\), unbounded as \(a\downarrow0\). This finite Majorana/GW model is not a physical link realization and gives no native probability bound. It rules out relying only on GW, reality, accretivity and uniform retained compression to bound the actual mass vertex. A native source-relative estimate on W, or a direct Pf/cofactor estimate with the full mass vertex, is still needed.

## Genuine control at positive mass for its naturally scaled response

On the **same unchanged massless terminal body law** as the [retained-row result](c15_native_retained_row_locality_2312.md) one can bound \(m^k\partial_m^k M(m)\), not the unscaled derivative at zero. Write \(\lambda=m/(1-m)\); exact algebra gives
\[
 A(m)=(1-m)(A+\lambda I+\lambda\alpha P),\qquad
 M(m)=(1-m)^{-1}(I+\lambda\alpha M_\lambda)^{-1}M_\lambda,
 \quad M_\lambda=Q(A+\lambda I)^{-1}Q^\dagger .
\]
For \(|m-m_0|=m_0/4\), \(0<m_0\le c\beta^{-3/2}\), one has \(\Re\lambda>0\), \(|\lambda|\le 2m_0\) and \(\|M_\lambda\|\le1/\alpha\). The two-inverse rank decomposition in the cited proof holds unchanged for complex \(\lambda\), replacing the perturbation magnitude by \(|\lambda|\) and using this same accretivity. With \(t=\beta^{-1/2}\) the resulting squared average difference from \(M(0)\) is \(O_b(\beta^{-1})\), uniformly on the circle; the prefactor \((1-m)^{-1}(I+\lambda\alpha M_\lambda)^{-1}\) costs an extra \(O(|m|)\) in operator norm by its convergent local Neumann expansion. Cauchy's formula applied to \(M(m)-M(0)\), then Jensen in the circle angle, yields
\[
 E_{\mu_A} \big[V_c^{-1}\|m_0^k\partial_m^k M(m_0)\|_{\mathrm{HS}}^2\big]
 \le C_{b,k}/\beta \qquad (k\ge1\ \text{fixed}).
\]
This includes \(m_0\) of order \(1/N\) and the actual mass vertex at that positive point; the probability law in the estimate stays \(\mu_A\) throughout. The shifted kernels' localization length can be of order \(1/m_0\), so this is not mesoscopic locality at that physical positive mass. It gives no uniform bound on either \(\dot M(0)\) or an unscaled original mass slope, and it does not infer a continuum signed Ward identity.
