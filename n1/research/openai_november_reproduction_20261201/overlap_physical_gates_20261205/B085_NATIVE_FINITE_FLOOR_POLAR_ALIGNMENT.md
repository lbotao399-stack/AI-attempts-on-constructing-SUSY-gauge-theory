# B08.5: exact polar alignment in the original finite-floor partition comparison

Use the actual admitted normal adjoint AP overlap \(D\), the true \(\Gamma\)-intertwining coisometry \(Q\) with \(P=Q^\dagger Q\), and the original terminal pivot \(A=D+\alpha P\). All matrix ranks below are complex ranks. Let \(B_{\rm floor}=D+mE_f\) be the compatible finite spectral floor, with \(E_f\) reducing the actual \(D,\Gamma,\mathcal J\). It is only a positive estimating contact. This identifies an exact additional signed geometry behind the pressure comparison; it does not assert that the original gauge law favors it.

## Invertible histories: the relevant coarse operator is the signed cross-chiral compression

On an invertible original bare history, the GW identity yields
\(D^{-1}=I+K\), \(K^\dagger=-K\), \(\Gamma K\Gamma=-K\).
The determinant lemma with the actual \(Q\) gives
\[
 \frac{p_A}{p_0}
 =(1+\alpha)^{r_Q/2}\det(1+t^2 Z^\dagger Z)^{1/2},
 \quad t=\frac{\alpha}{1+\alpha},\quad
 Z=(Q K Q^\dagger)_{+,-}.
\]
Indeed \(Q K Q^\dagger\) in the coarse chiral splitting is
\(\begin{psmallmatrix}0&Z\\-Z^\dagger&0\end{psmallmatrix}\);
the ordinary complex block determinant is \(\det(1+t^2Z^\dagger Z)\) independently of equality of the two chiral dimensions. The physical oriented Pf ratio is the positive half-root of the determinant. This expression is nonnegative, but \(Z\) is a singular-vector **compression of a signed inverse**, not the compression of its absolute value.

Since \(D\) is normal and \(\Re D=|D|^2\), the actual spectral floor ratio is exactly
\[
 \frac{p_{B_{\rm floor}}}{p_0}
 =\prod_{i\in f}(1+2m+m^2/\sigma_i(D)^2)^{1/4},
\]
counting each selected complex slot once. Thus the comparison of the two original-history pressures is a ratio between the selected bare inverse scales and the singular values of the **actual opposite-chirality** coarse reader \(Z\). A volume-free hard factor alone or a count of sizable positive capture singular values does not lower this signed reader.

For a purely algebraic warning (not a native gauge fixture), take two spatial slots per chirality with doubled Kramers reality, chiral involution \(\operatorname{diag}(I,-I)\), and
\[
 D=\begin{pmatrix}
 \epsilon^2 I & \epsilon\sqrt{1-\epsilon^2}\,S\\
 -\epsilon\sqrt{1-\epsilon^2}\,S^\dagger&\epsilon^2 I
 \end{pmatrix},
\]
where \(S\) swaps the two spatial slots and is identity on the Kramers pair. This normal \(D\) satisfies the exact GW and charge reality identities. Let \(Q\) select the first spatial slot in each chirality, still a compatible coisometry. The coarse compression has maximal coarse rank and every nonzero capture singular value is one (the full low cluster does have a kernel for this compression), but \(Z=0\) because the signed inverse sends each selected slot into the *unselected opposite-chirality* slot. Consequently \(p_A/p_0=(1+\alpha)^{r_Q/2}\), while a positive \(|D|+\alpha P\) determinant or a nonempty floor with \(\epsilon/\alpha\to0\) grows by powers in that same ratio. This excludes a reverse exterior-product comparison based only on normal/GW/charge and unsigned \(P\). It does not show that the original lattice ensemble contains such an algebraic arrangement.

## Exact bare nulls: real coarse capture separates from signed polar alignment

Now let \(K_0=\ker D\), \(d_0=\dim K_0\), \(U=Q|_{K_0}\), and let \(D_1\) be the invertible complementary bare overlap. If \(U\) is not injective, \(A\) has a zero and its physical Pfaffian vanishes. In fact
\(\ker A=\ker D\cap\ker Q\) by the exact original accretive energy. If \(U\) is injective, set \(Y=\operatorname{ran}U\) in the true coarse space and \(P_{Y^\perp}\) its orthogonal complement. The original kernel Schur formula uses
\[
 M=I+\alpha Q_1 D_1^{-1} Q_1^\dagger,\quad
 \det A=\det D_1\det M\,\alpha^{d_0}\det(U^\dagger M^{-1}U).
\]
The Jacobi complementary-minor identity eliminates the reciprocal \(M\) exactly:
\[
 \det M\det(U^\dagger M^{-1}U)
 =\det(U^\dagger U)\det(M|_{Y^\perp}^{\rm comp}).
\]
To check it, write \(U=I_Y (U^\dagger U)^{1/2}\) using the isometric factor \(I_Y\), then apply the block inverse determinant identity to the \(Y\)-compression of \(M^{-1}\); the \(Y^\perp\) compression of \(M\) is invertible by accretivity. No Euclidean chirality phase is chosen in this identity.

Write \(D_1^{-1}=I_1+K_1\); then \(Q_1Q_1^\dagger=I-UU^\dagger\). On \(Y^\perp\) the \(UU^\dagger\) term vanishes exactly and
\[
 M|_{Y^\perp}^{\rm comp}
  =(1+\alpha)I_{Y^\perp}
    +\alpha P_{Y^\perp}Q_1 K_1 Q_1^\dagger P_{Y^\perp}.
\]
The space \(Y\) is chiral since \(Q\) intertwines \(\Gamma\) on the original kernel, so this anti-Hermitian compression is again odd. With \(Z_\perp\) its opposite-chirality block, the exact **raw** original body is
\[
 p_A=p_{\rm red}\,\alpha^{d_0/2}\det(U^\dagger U)^{1/2}
       (1+\alpha)^{(r_Q-d_0)/2}\det(1+t^2 Z_\perp^\dagger Z_\perp)^{1/2},
 \qquad p_{\rm red}=|\det D_1|^{1/2}.
\]
This cleanly separates actual kernel visibility and the signed polarization in the remaining coarse rows. It is not an identity in a law divided by \(p_0=0\).

The analogous floor body is the complementary unraised/floored normal product, with a factor \(m\) per raised complex null slot before taking the half-root; an unraised exact zero makes that body vanish. Any global finite-floor partition proof must therefore handle both the raw original zero sectors (including original pivot zeros) and the invertible weighted comparison above. The exact identities alone do not bound either ambient supplier or close B08.5.
