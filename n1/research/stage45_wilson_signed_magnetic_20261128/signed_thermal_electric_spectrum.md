# Electric plaquette spectra in the signed thermal Wilson–Majorana state

Use the compact Wilson gauge action and one adjoint Wilson–Majorana field with antiperiodic fermion time. Let the spatial and temporal Wilson coefficients initially both equal \(\beta\ge1\), and let \(m\) lie in a fixed compact interval \(J\subset(-1,\infty)\). The original normalized signed thermal functional is denoted \(\langle\cdot\rangle_m\). For an electric plaquette with fundamental quaternion \(Q=q_0I+2q^a T_a\), \(T_a=-i\sigma_a/2\), define \(u=1-q_0\). There is a constant depending only on \(J\) such that, for every finite spatial and temporal box,
\[
 |\langle u\rangle_m|\le C_J/\beta,\qquad
 \langle |q|^2\rangle_m\le 3/\beta. \tag{1}
\]
The second inequality is one-sided. The positive probability space below concerns the Peter–Weyl labels of a transfer boundary. It does not give a positive joint law of the gauge links on adjacent time slices.

A Fourier cutoff on an individual electric plaquette with the aligned coherent endpoint field also gives \(O(\beta^{-1/2})\) in thermal operator quadratic mean. Two such field insertions on distinct gaps and distinct endpoint slices give \(O(\beta^{-1})\) in the normalized signed source coefficient. The source and cutoff are stated precisely below.

## Positive boundary spectral law

Use the exact canonical thermal transfer, with spatial multiplier \(D=vF_m^{\rm can}\), gauge convolution \(K_b\) at temporal coupling \(b\), and
\[
 T_b=D^{1/2}K_bD^{1/2},\qquad Z_m(b,\beta)=\operatorname{Tr}_{\rm phys}T_b^{N_t}.
\]
The notation \(D\) in this section is a spatial Fock multiplication operator. All traces include the original physical gauge projection and temporal holonomy. The alternative positive representation \(T'_b=K_b^{1/2}D K_b^{1/2}\) has the same nonzero spectrum.

On one bond the convolution of \(W_b(Q)=e^{-b(1-q_0)}\) has eigenvalue
\[
 a_\nu(b)=\frac{2e^{-b}}b I_\nu(b),\qquad\nu=1,2,\ldots ,
\tag{2}
\]
on the irrep of dimension \(\nu\). The character integral gives (2): use normalized class Haar \((2/\pi)\sin^2\theta\,d\theta\), character \(\sin(\nu\theta)/\sin\theta\), divide by \(\nu\), and integrate once by parts. The modified Bessel series shows \(I_\nu(b)>0\). An entire boundary has a commuting family of link-irrep projections \(\Pi_{\boldsymbol\nu}\). The projections commute with simultaneous slice gauge transformations because left and right rotations preserve each link's irrep. For a nonnegative function \(H\) of these labels define
\[
 \mathbb E_\beta H=Z_m(\beta,\beta)^{-1}
 \operatorname{Tr}_{\rm phys}\!left(
 T_\beta^{N_t-1} D^{1/2}K_\beta^{1/2}H K_\beta^{1/2}D^{1/2}\right). \tag{3}
\]
On bounded \(H\) this is the sum of the nonnegative weights of the joint projections times \(H(\boldsymbol\nu)\). The weights sum to one by normal convergence of the projection resolution in a positive trace. Alternatively, (3) is exactly \(\operatorname{Tr}_{\rm phys}((T'_\beta)^{N_t}H)/Z_m\) by cyclicity. Nonnegative unbounded marks are obtained by monotone approximation. The distribution is invariant under spatial translations, with no equality of the three bond orientations needed.

To control its labels, let
\[
 r_\nu(b)=b I_\nu'(b)/I_\nu(b),\quad
 S_\nu(b)=\sqrt{b^2+\nu^2},\quad \phi_b(\nu)=S_\nu(b)-b.
\]
The Bessel equation gives \(b r_\nu'=b^2+\nu^2-r_\nu^2\). Its power series near zero starts at \(\nu+b^2/(2(\nu+1))\). The upper barrier \(r_\nu\le S_\nu\) starts strictly above that series and cannot be crossed because \(r_\nu'=0\) at a contact. The lower barrier \(S_\nu-1\le r_\nu\) starts strictly below the series. At a contact the right side of the equation is \(2S_\nu-1\ge S_\nu\), whereas \(bS_\nu'=b^2/S_\nu<S_\nu\). Therefore
\[
 \phi_b(\nu)-2\le b\partial_b\log a_\nu(b)\le\phi_b(\nu)-1.
\tag{4}
\]
On \([\beta,2\beta]\) use \(\phi_b(\nu)\ge\phi_\beta(\nu)/2\). Integrating (4) gives \(a_\nu(2\beta)/a_\nu(\beta)\ge 4^{-1}e^{c\phi_\beta(\nu)}\) with \(c=(\log2)/2\). Hence, writing \(V_s\) for the slice volume and marking all \(3V_s\) links at one boundary, convolution order gives
\[
 \mathbb E_\beta e^{c\sum_\ell\phi_\beta(\nu_\ell)}
 \le4^{3V_s}\frac{\operatorname{Tr}_{\rm phys}(T_\beta^{N_t-1}T_{2\beta})}{Z_m(\beta,\beta)}
 \le4^{3V_s}\left(\frac{Z_m(2\beta,\beta)}{Z_m(\beta,\beta)}\right)^{1/N_t}.\tag{5}
\]
The last bound is Schatten Hölder at the same temporal period and in the same physical Hilbert space. The one-period case makes it an equality at that step.

The pure-gauge partition \(Z_g\) supplies a common comparison. The canonical density is a congruence of the diagonal occupation weights \(\prod_{i\ \mathrm{unoccupied}} b_i\) with \(B_m\ge(1+m)I\). Its vacuum expectation is at least \(\det B_m\ge(1+m)^{6V_s}\), since the pair-creation factor has vacuum component one. Compress \(T'_b\) to invariant gauge functions tensored with the Fock vacuum. The compressed operator is at least \((1+m)^{6V_s}\) times the pure-gauge transfer, so the min–max eigenvalue comparison yields \(Z_m(b,\beta)\ge(1+m)^{6V}Z_g(b,\beta)\), \(V=N_tV_s\). The other direction \(Z_m(b,\beta)\le(8+|m|)^{6V}Z_g(b,\beta)\) follows from the uniform Wilson operator norm and the exact oriented Pfaffian. Moreover \(Z_g(2\beta,\beta)\le Z_g(\beta,\beta)\) by the pointwise pure-gauge integrand. It follows that the right side of (5) is at most \(e^{C_J V_s}\). Jensen and spatial translation invariance now give
\[
 \mathbb E_\beta\phi_\beta(\nu_\ell)\le C_J
 \quad\text{for every individual spatial bond }\ell. \tag{6}
\]
Indeed each orientation has \(V_s\) translates and all three summands are nonnegative.

## Exact signed scalar marks

Marking one temporal plaquette by \(u\) replaces its convolution eigenvalue by \(-a_\nu'(\beta)\). Spatial and all other temporal gauge factors, fermionic source normalization, and the physical projection are unchanged. By (3)–(4),
\[
 \langle u\rangle_m=-\mathbb E_\beta\partial_\beta\log a_{\nu_\ell}(\beta),
 \qquad
 (1-\mathbb E_\beta\phi_\beta(\nu_\ell))/\beta\le\langle u\rangle_m\le2/\beta.
\]
This and (6) give the first bound in (1). For the quaternion square \(|q|^2=2u-u^2\), the mark is \(-2a_\nu'-a_\nu''\). Substitute \(I_\nu=a_\nu\beta e^\beta/2\) in the Bessel equation to obtain the exact ratio
\[
 \frac{-2a_\nu'-a_\nu''}{a_\nu}
    =\frac{3r_\nu(\beta)-\nu^2-2}{\beta^2}\le\frac3\beta.
\tag{7}
\]
The upper bound uses \(r_\nu\le\beta+\nu\) and \(3\nu-\nu^2-2\le0\) on positive integers. For high \(\nu\), the ratio is negative and unbounded below. The smooth kernel makes this marked trace absolutely convergent at each finite cutoff. The first moment in (6) alone gives no uniform second moment of unbounded \(\nu\).

For any fixed \(L>0\), however, the identity \(\nu^2=(\sqrt{\beta^2+\nu^2}+\beta)\phi_\beta(\nu)\) gives
\[
 \mathbb E_\beta\frac{(\nu_\ell^2-1)\mathbf1_{\nu_\ell\le L\beta}}{\beta^2}
 \le C_{J,L}/\beta.\tag{8}
\]
Also \(\phi_\beta(\nu)\ge c_L\nu\) on \(\nu>L\beta\), so \(\mathbb E_\beta(\nu_\ell/\beta)\le C_J/\sqrt\beta\) by taking \(L=1\), applying (8) to the low part, and (6) to the high part.

## A cutoff electric endpoint source

Take a temporal gauge gap from spatial configuration \(U\) to \(V\) and an oriented spatial bond \(\ell=(x,y)\). The quaternion \(Q=V_\ell U_\ell^{-1}\) is the electric plaquette based at the initial site \(x\) in temporal gauge. Define the left differential \(X_\ell^a f(U)=\left.\frac d{ds} f(\ldots,e^{sT_a}U_\ell,\ldots)\right|_{s=0}\). Then
\[
 q^a(Q)K_\beta(U,V)=\frac2\beta (X_\ell^a K_\beta)(U,V).\tag{9}
\]
Indeed \(Q\) changes to \(Qe^{-sT_a}\), so \(\partial_s q_0=q^a/2\), and \(X_\ell^a\) commutes with the central convolution and the bond irrep projections. Put \(P_{\ell,L}=\mathbf1_{\nu_\ell\le L\beta}\). The cutoff mark replaces the kernel on that gap by \(2X_\ell^aP_{\ell,L}K_\beta/\beta\). Equivalently the marked coefficient is this modified kernel divided by the positive unmarked one, with the other bonds unchanged. Formula (9) is recovered without the projection.

At the initial endpoint use the **creation coherent half** of the canonical Majorana field. With fixed two-spin row \(b\), write \(C_a=\sum_\sigma b_\sigma c_{x,\sigma,a}^\dagger\). In the exact canonical coherent map the marked local density is \(F_m^{\rm can} C_a\), with overlap one. Thus the marked piece of the cyclic transfer word is \(D C_a K_\beta^{1/2}(2X_\ell^aP_{\ell,L}/\beta)K_\beta^{1/2}\). The bounded bare \(C_a\) commutes with the gauge convolutions and their differentials. In the \(T'_\beta\) representation the exact insertion between positive transfer powers is therefore
\[
 J_{\ell,L}(b)=\frac2\beta\sum_a C_a X_\ell^a P_{\ell,L}.\tag{10}
\]
For the final endpoint use the annihilation coherent half with local mark \(C_aF_m^{\rm can}\), and place the same marked gap before that local density. Moving \(C_a\) through the half-convolution again gives (10) with annihilators. No commuting step through \(F_m^{\rm can}\) is used. The two color vectors in each contraction rotate in the same adjoint representation at \(x\), so \(J_{\ell,L}\) preserves the physical Hilbert space. The sign for a reversed plaquette orientation follows directly from (9). For two marks one can choose the temporal seam away from their distinct gaps when \(N_t\ge3\). The remaining holonomy integration then gives the same physical projection. Distinct endpoint slices retain the original ordered source convention without a contact multiplication of coherent maps.

The Casimir identity \(-\sum_a(X_\ell^a)^2=(\nu_\ell^2-1)/4\) on the link irrep gives
\[
 J_{\ell,L}^\dagger J_{\ell,L},\ J_{\ell,L}J_{\ell,L}^\dagger
 \preceq C\|b\|_2^2\frac{(\nu_\ell^2-1)P_{\ell,L}}{\beta^2}.
\]
To see this, bound the squared norm of the sum of three terms by three times the sum of their squares, use \(\|C_a\|\le\|b\|_2\) and commute the bare Fock factors with the color derivatives. By (8), both normalized thermal quadratic means are at most \(C_{J,L}\|b\|_2^2/\beta\). For two such marks on distinct gaps and endpoint slices, matrix-entry Cauchy–Schwarz and Hölder in the eigenbasis of \(T'_\beta\) give
\[
 \left|\frac{\operatorname{Tr}_{\rm phys}((T'_\beta)^{N_t-n}J_1(T'_\beta)^n J_2)}{Z_m(\beta,\beta)}\right|
 \le C_{J,L}\frac{\|b_1\|_2\|b_2\|_2}{\beta},\qquad 0<n<N_t.
\tag{11}
\]
For example the first squared Cauchy–Schwarz factor is bounded by \((\operatorname{Tr}(T'_\beta)^{N_t}J_1J_1^\dagger)^{1-n/N_t}(\operatorname{Tr}(T'_\beta)^{N_t}J_1^\dagger J_1)^{n/N_t}\). The same computation gives the other factor, with complementary exponents.

The unsubscripted untruncated version of (10) also has a bound for a single midpoint mark with a bounded Casimir-commuting operator. Indeed \(J/\nu_\ell\) is bounded by \(C\|b\|_2/\beta\) and commutes with \(\nu_\ell\), so cyclic trace factoring through \(\nu_\ell^{1/2}\) uses the first moment after (8). This statement also applies to a bounded gauge-covariant Fock polynomial made of one coherent half in place of the linear \(C_a\), with the corresponding sum of its operator norms. Only one angular momentum factor is paid in this estimate.

The electric spectral cutoff changes the inserted coefficient. The unrestricted two-source estimate for the complete electric clover, which uses both coherent halves and unbounded angular momentum, remains unresolved. In particular the one-sided signed square (7) is not a positive quadratic source moment.

The canonical source convention and physical seam projection are those of
[the original source transfer theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md).
The spatial curvature counterpart is stated in
[the multiple-time mark note](signed_thermal_magnetic_curvature.md).
