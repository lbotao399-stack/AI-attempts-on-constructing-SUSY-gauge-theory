# E03 candidate: exact adjoint overlap vacuum contact and quantified diagonal subtraction

Pinned route main a905311353a44b5a1f2ada90d032f6bf88018248. Input definitions: n1/research/overlap_adjoint_20261205/{ward20_current_and_defect.md,measure_and_chiral.md,gauge_weight.md,spectral_mass.md}; literal E03 acceptance in n1/milestones/catalog.md. Use the open positive-coupling convention for current factors and the normalized *actual* overlap gauge/Majorana measure \(\langle\cdot\rangle_m\), including the collar, all topological components, all thermal signs and every color/spin component. Bare formula holds for \(\beta\ge0\) as well. The interval is \(0\le m\le1\) of ward20. No transfer of a Wilson expectation.

## 1. Fixed sign, exact polynomial contact, and all Clifford factors

Let \(G_x^a=\gamma(F^a(x))=\frac12\sum_{\rho,\sigma=1}^4\gamma^{\rho\sigma}F_{\rho\sigma}^a(x)\). Use the original full column current \(S_\mu=\sum_a G^a\gamma_\mu\lambda^a\) and the specified curvature-gluino row \(J(y)=\sum_b\bar\lambda^b(y)G_y^b\) with \(\bar\lambda^b=(\lambda^b)^TC\). With \(T_a=-i\sigma_a/2\) and \({\rm tr}_{\bf2}T_aT_b=-\delta^{ab}/2\), their equivalent fundamental trace forms are \(S_\mu=-\sum_{\rho,\sigma}\gamma^{\rho\sigma}\gamma_\mu{\rm tr}_{\bf2}(F_{\rho\sigma}\lambda)\) and \(J=-\sum_{\rho,\sigma}{\rm tr}_{\bf2}(\bar\lambda F_{\rho\sigma})\gamma^{\rho\sigma}\). No additional \(\tfrac12\) or second Majorana copy enters.

Order the two odd insertions **current first, spectator second**. With \(A=CD_m\), \(p_m(U)={\rm Pf}(A)\) in the packet's Pfaffian orientation, left Berezin differentiation gives \(\partial_j \exp(\lambda^TA\lambda/2)=(A\lambda)_j\exp(\lambda^TA\lambda/2)\). Integration of the derivative of \(\exp(\lambda^TA\lambda/2)\bar\lambda_k\) gives
\[
 \int d\lambda\,e^{\lambda^TA\lambda/2}(D_m\lambda)_i\bar\lambda_k
 =-p_m(U)\sum_j(C^{-1})_{ij}C_{jk}
 =-p_m(U)\delta_{ik}.
\]
Here \(i,k\) index all site, color, spin coordinates. This is a polynomial identity for every skew \(A\), even when \(p_m(U)=0\); no physical inverse of \(D_m\) occurs. The contact of the actual divergence equation (6) in ward20, whose literal overlap coefficient is \(+2G^a(D_m\lambda)^a\), is consequently
\[
 \mathscr C_m(x,y)=-2\delta_{xy}\left\langle\sum_a(G_x^a)^2\right\rangle_m .
\tag{E03.1}
\]
This is the same point contact as specializing (10) to the full row \(J\). Other terms in (6), and the separate original-link derivative in the full variation (20), are not folded into (E03.1) or declared absent.

Set \(\varepsilon_{1234}=+1\) and \(\chi=\gamma_1\gamma_2\gamma_3\gamma_4={\rm chir}\), exactly as in the pinned donor Cliff.lean grading_rule. Let
\[
 E_F(x)=\sum_{a,\rho<\sigma}(F_{\rho\sigma}^a(x))^2,\qquad
 P_F(x)=\sum_{a,\rho,\sigma,\kappa,\ell}\varepsilon_{\rho\sigma\kappa\ell}
              F_{\rho\sigma}^a(x)F_{\kappa\ell}^a(x).
\]
The Clifford product gives
\[
 \sum_a (G_x^a)^2
 =-E_F(x)I_4+\tfrac14P_F(x)\chi
 =\sum_{\rho,\sigma}{\rm tr}_{\bf2}(F_{\rho\sigma}F_{\rho\sigma})I_4
  -\tfrac12\sum_{\rho,\sigma,\kappa,\ell}\varepsilon_{\rho\sigma\kappa\ell}
    {\rm tr}_{\bf2}(F_{\rho\sigma}F_{\kappa\ell})\chi .
\tag{E03.2}
\]
In an unordered-plane expansion, equal planes square to \(-I\); pairs sharing one index anticommute; disjoint planes have product \(\varepsilon_{\rho\sigma\kappa\ell}\chi\). Rewriting the ordered-plane epsilon sum gives exactly its factor \(1/4\). Thus the full bare contact is \( \delta_{xy}[2\langle E_F(x)\rangle_m I_4-\tfrac12\langle P_F(x)\rangle_m\chi]\). In particular the scalar sign and factor differ from the old Wilson credit.

## 2. Actual Pfaffian invariance and the zero-total-momentum matrix

Reflect one spatial coordinate \(i\), write \(r\) for its pullback on sites/links, and act on the spinor by \(B_i=i\chi\gamma_i\). This is a Hermitian involution; it conjugates \(\gamma_i\) to \(-\gamma_i\), fixes the others, and flips \(\chi\). Its trace is zero (it anticommutes with \(\chi\)), so its eigenvalues \(+1,-1\) occur twice each and \(\det B_i=1\). The donor identity \(\gamma_i {\rm spinJ}={\rm spinJ}\,\overline{\gamma_i}\), Hermiticity and \(C={\rm spinJ}^{-1}\chi\) give \(\gamma_i^TC=-C\gamma_i\); also \(\chi^TC=C\chi\). Thus \(B_i^TC=CB_i\) and \(B_i^TCB_i=C\). The combined site/spin matrix \(R_i\) also preserves \(C\) and has determinant one because every site permutation moves blocks of even size 12. The seam is temporal and unaffected by this spatial reflection.

On reflection, the original lattice translation in direction \(i\) is swapped with its adjoint after site pullback; other directions are preserved. For the donor frame \(H_0=-1+\sum_\mu[1-\tfrac12(T_\mu+T_\mu^\dagger)+\tfrac12\gamma_\mu(T_\mu-T_\mu^\dagger)]\), the reversed hop and reversed \(\gamma_i\) cancel, so \(H_0(U^r)=R_i H_0(U)R_i^{-1}\). Since \(H=\chi H_0\), \(H(U^r)=-R_i H(U)R_i^{-1}\), and odd polarity on the admitted Hermitian gap domain obeys \({\rm polarity}(H(U^r))=-R_i{\rm polarity}(H(U))R_i^{-1}\). The two signs cancel in \(D=(1+\chi{\rm polarity}(H))/2\) and hence in \(D_m\). Therefore \(CD_m(U^r)=R_i^{-T}CD_m(U)R_i^{-1}\), which fixes the original Pfaffian polynomial, including at \(m=0\). The collar times Wilson factor is central and inversion invariant, so orientation changes of plaquettes and links preserve the actual product weight and Haar measure.

The four based positively oriented clover loops are permuted under pullback, and the orientation is reversed precisely for planes containing \(i\); inverse loops change \(U-U^{-1}\) by a minus sign. Hence \(P_F(x)\) is a pseudoscalar, not merely a candidate topological charge. Reflection reverses its expectation at the reflected point. Translations preserve the same normalized expectation: site translations conjugate the covariant shifts, the temporal one being lifted antiperiodically to the spinor coordinates (its wrap signs on 12-dimensional blocks have determinant 1). They preserve \(C\) and the original gauge weights, so the same Pfaffian congruence argument applies. Consequently \(\langle P_F(x)\rangle_m=0\) and \(\langle E_F(x)\rangle_m=e_m\) is independent of \(x\). The exact bare zero-total-momentum contact matrix per site is
\[
 \boxed{\mathsf M_m=+2e_m I_4,\qquad e_m=\frac{1}{Z_m}\int dU\,\prod_p W_\beta(U_p)\,p_m(U) E_F(0;U).}
\tag{E03.3}
\]
This reflection is not a claim of time reflection positivity or charge-zero support. If the thermal external labels are half-integers in time, zero *total* momentum still means that the dual profile times the second profile is periodic with zero Fourier label. There is no constant thermal spinor requirement.

## 3. Actual curvature moment and smooth-test remainder

Write \(U_p=u_{p,0}I-i\mathbf u_p\cdot\boldsymbol\sigma\). Then \(F_{\rho\sigma}^a(x)=\frac12\sum_{p\in{\rm clover}_{\rho\sigma}(x)}u_p^a\). Since \(|\mathbf u_p|^2=1-u_{p,0}^2\le2(1-u_{p,0})=\|1-U_p\|_{\mathrm{op}}^2\), and every plaquette on the actual closed gauge support satisfies \(\|1-U_p\|\le1/120\), Cauchy–Schwarz gives \(\sum_a(F_{\rho\sigma}^a)^2\le4/120^2\), and therefore \(0\le E_F(x)\le24/120^2=1/600\). The actual overlap \(p_m\) is positive for \(m>0\) and nonnegative for \(m=0\) with \(Z_0>0\) by the pinned measure/spectral results. Thus \(e_m\le1/600\) after dividing by the *same* original \(Z_m\). No ratio of absolute to signed partition appears. In particular \(\|\mathsf M_m\|\le1/300\), uniformly in \(m,\beta,N\).

On a fixed physical torus of side \(L\), \(a=L/N\), let \(\Phi(x,y)\) be any fixed smooth two-point test with the correct dual thermal signs, allowing arbitrary independent full spin components. Its diagonal \(\psi(x)=\Phi(x,x)\) is smooth periodic; scalar or componentwise matrix tests are sufficient. For a product, \(\psi=\overline f\,h\) in the usual dual pairing. With original engineering factors \(a^{-9/2}\) for divergence and \(a^{-7/2}\) for the spectator, and volume weights \(a^4\) for each insertion, the Kronecker contact pairs as \(\mathsf M_m\sum_{x\in(\mathbb Z/N)^4}\psi(ax)\). The vacuum subtraction is exactly
\[
 a^{-4}\mathsf M_m\int_{T^4}\psi(u)\,d^4u ,
\tag{E03.4}
\]
using the actual cutoff's own mean. For Fourier coefficients normalized by \(L^{-4}\), the difference equals \(\mathsf M_m N^4\sum_{k\ne0}\widehat\psi(Nk)\). Therefore for every integer \(s>4\), in each component or fixed matrix norm,
\[
 \|\mathrm{remainder}\|
 \le \frac{1}{300}N^{4-s}
   \sup_{q\in\mathbb Z^4}(1+|q|)^s\|\widehat\psi(q)\|
   \sum_{k\ne0}|k|^{-s}.
\tag{E03.5}
\]
In particular \(s=6\) gives \(O(N^{-2})\). On a fixed-shape rectangular physical torus use \((\prod_i N_i)N_{\min}^{-s}\) with the identical seminorm. If the canonical current is \(S_\mu/g\), multiply by \(g^{-1}\) in (E03.3)–(E03.5); if the spectator is also divided by \(g\), use \(g^{-2}\). At \(g_N^2=K/\log N\) these change the \(s=6\) remainder to \(O(N^{-2}\sqrt{\log N/K})\) and \(O(N^{-2}\log N/K)\), respectively. These bounds impose no trajectory on \(m\) within the stated interval.

This is the single vacuum E03 contact. With independent additional fermionic spectators, (8) both leaves a fluctuating curvature insertion and permits further source collisions with independent graded signs. Replacing all of these by (E03.3) is not justified. No claim of E12, conserved renormalized current, or supercharge normalization. Independent acceptance review requested before ledger credit.

## Exact replay

Adjacent verify_overlap_E03.py uses the donor's exact Gaussian-integer gamma/C representation, Majorana top-coefficient extraction in both nonsingular and singular skew examples, independent reflection/Clifford algebra including the donor H and polarity signs, exact oriented clover-loop permutations, and Fourier alias examples. Its finite computations replay coefficients; the continuous group and smooth-test statements use the analytic arguments above.

Exact replay returned exit 0 with 249 assertions: 21 donor, 15 spatial spin reflection, 24 overlap sign/covariance, 18 clover-word reflection, 9 Clifford, 9 full contact, 64 each forward/reversed Berezin order, and 25 thermal Fourier aliases.

