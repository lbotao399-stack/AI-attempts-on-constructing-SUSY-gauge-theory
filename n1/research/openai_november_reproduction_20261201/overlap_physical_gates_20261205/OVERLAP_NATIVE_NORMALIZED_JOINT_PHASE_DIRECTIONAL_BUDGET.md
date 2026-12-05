# Actual normalized joint phase and its native one-link directional budget

Keep the original literal separated primitive \(J=\Pi(f^\dagger A_m^{-1}g)\), where \(\Pi\) is the fixed real or imaginary physical source projection, \(m\asymp N^{-2}>0\), \(A_m=D_m+\tau Q_b^\dagger Q_b\), \(D_m=D+m(I-D)\), physical adjoint AP spin, and true terminal at \(b\asymp N,\tau\asymp b^{-1}\). All statements use the original same-history data, not a flat/background replacement. They bound sensitivity to native directions, not the original ambient signed value or an accepted sign-flow rate.

## Exact opposite-chiral angular normal form

For the actual stated polarization, the first spinor obeys \((\gamma_2+i\gamma_3)\chi=0\) and \((-i\gamma_4\gamma_1)\chi=\chi\). The product of the two commuting Clifford involutions \(i\gamma_2\gamma_3\), \(i\gamma_1\gamma_4\) is \(-\Gamma\) when \(\Gamma=\gamma_1\gamma_2\gamma_3\gamma_4\), so \(\chi\) has definite chirality; the fixed \(\gamma_4\) conversion flips it. Use the corresponding opposite-chiral ordered rows after Majorana conversion (the next directional estimate does not require this chirality condition). Canonical \(Q_b\) commutes with the chiral grading and \(A_m^\dagger=\Gamma A_m\Gamma\). Write \(H=\Re A_m\succeq mI\), with blocks \(H_\pm\), and \(K=(A_m-A_m^\dagger)/2\), with off-diagonal block \(K_{+-}\) and lower block \(-K_{+-}^\dagger\). Set \(\mathcal C=H_+^{-1/2}K_{+-}H_-^{-1/2}\). The exact block inverse of the whitened matrix \(\begin{pmatrix}I&\mathcal C\\-\mathcal C^\dagger&I\end{pmatrix}\) has positive diagonal blocks \((I+\mathcal C\mathcal C^\dagger)^{-1}\), \((I+\mathcal C^\dagger\mathcal C)^{-1}\), and upper block \(-\mathcal C(I+\mathcal C^\dagger\mathcal C)^{-1}\). Define \(R_u=\Re(u^\dagger A_m^{-1}u)\), \(P_\times=\sqrt{R_fR_g}\), and \(\eta=J/P_\times\) where both rows are nonzero. Hence
\[
 \eta=-\Pi\langle u,\mathcal C v\rangle,\quad
 u=\frac{(I+\mathcal C\mathcal C^\dagger)^{-1/2}H_+^{-1/2}f}{\sqrt{R_f}},
 \quad
 v=\frac{(I+\mathcal C^\dagger\mathcal C)^{-1/2}H_-^{-1/2}g}{\sqrt{R_g}},
 \qquad \|u\|=\|v\|=1 .
\]
The proper singular-shell weights are the **two actual normalized source projections** in this same physical \(\mathcal C\) frame. A large \(\|\mathcal C\|\), two large row norms, or two separate positive marked pressures say nothing about their joint signed alignment. Canonical contact stays inside \(H_\pm\).

For any actual chirality-preserving unitary translation lift \(S\) (fixed in the compared gauge frame, or gauge-covariant using unitary original path transports), \(A'=S^\dag A_mS\), \(G'=A'^{-1}\), \(G=A_m^{-1}\). For chosen phases \(\lambda,\mu\), put \(e_f=Sf-\lambda f\), \(e_g=Sg-\mu g\). One then has the exact identity
\[
 (1-\bar\lambda\mu)\,f^\dag Gg
 =(G^\dag f)^\dag(A'-A_m)G'g
   +e_f^\dag G Sg+\bar\lambda f^\dag G e_g .
\]
The first term uses the actual two energy-normalized arms and the same-history weighted \(H^{-1/2}(A'-A_m)(S^\dag H S)^{-1/2}\); the other terms are actual source angle leakage. Thus the earlier balanced-sector zero is exactly the case when all three actual terms vanish. No uniform small spatial-translation defect is inferred from thermal energy.

## Actual native one-link total first variation, including every terminal contact

Pick \(\Theta(V)\) native positive links \(e\) in a physical spacetime slab outside both literal source supports and their stencils, and normalized Haar Lie generators \(X_e^a\) on those links. The actual \(f,g\) stay fixed under these off-source motions; \(Q_b(U)\) need not. For any row \(w\), set
\[
 \ell_w=H^{1/2}G^\dagger w/\sqrt{R_w},\qquad
 r_w=H^{1/2}G w/\sqrt{R_w}.
\]
Both have norm one, by the two exact identities for \(\Re G\). With \(X=X_e^a\), \(\mathscr E_X=H^{-1/2}(X A_m)H^{-1/2}\), the literal derivative satisfies
\[
 X\eta
 =-\Pi\langle\ell_f,\mathscr E_Xr_g\rangle
 +\frac{\eta}{2}\Re\!\left(
       \langle\ell_f,\mathscr E_Xr_f\rangle+
       \langle\ell_g,\mathscr E_Xr_g\rangle\right).
\]
This is the derivative in the original geometric normalization including its own moving cofactor denominator, not a frozen propagator derivative.

For any such pair of rows the donor part of the sum of absolute matrix elements of \(\mathscr E_{X_e^a}\) is \(\le C/m\). Indeed a common gapped donor contour expresses \(X D\) by two contour resolvents with \(X H_W\) between them. The operator \(X H_W\) has bounded norm supported on the two true native endpoints of its link. For fixed contour \(z\), bound its marked matrix element by the product of the endpoint norms of the two contour-propagated actual arms (put the unchanged \(\Gamma/2\) on the appropriate side). Summing absolute values over links and generators using Cauchy and bounded endpoint multiplicity costs only the product of the full arm norms. Contour resolvents and contour length are uniformly bounded on the original admitted gap. Finally \(\|G^\dag f\|/\sqrt{R_f},\|Gg\|/\sqrt{R_g}\le m^{-1/2}\), by the true \(H\succeq mI\). This step is fieldwise and includes the original AP shifts.

For the contact part \(X(\tau Q_b^\dagger Q_b)\), use the **actual rooted normalized paths** in each block \(B\). For any original field vector \(\psi\), triangle over differentiated within-block paths gives
\[
 \sum_{e,a\ {\rm touching\ paths\ of}\ B}
   \|(X_e^a Q_b)_B\psi\|
 \le C b\,\|\mathbf1_B\psi\|.
\]
In fact the derivative of a unitary transport product has bounded norm for each marked path step; summing all links first counts at most \(Cb\) steps for each site. Its normalized average costs \(b^{-2}\sum_{x\in B}\|\psi_x\|\le \|\mathbf1_B\psi\|\) since \(|B|=b^4\). For the canonical disjoint actual blocks no shell-path density assumption is needed. After pairing with the unchanged other coarse arm in each block and summing blocks by Cauchy, the normalized contribution from \(\tau Q_b^\dagger(XQ_b)\) (and its adjoint) is \(\le C b\sqrt{\tau/m}\): use \(\sqrt{\tau}\|Q_b Gw\|\le \sqrt{R_w}\) and also its adjoint-propagated form, from the true \(H\succeq\tau Q_b^\dagger Q_b\). This explicitly retains the repeated source-side terminal contacts.

Combining both terms and the normalization derivative gives the actual uniform link-average estimate
\[
 \frac1{\#\{e\}}\sum_{e,a}
    \left|X_e^a\,\operatorname{arsinh}\eta\right|
 \le C\,\frac{m^{-1}+b\sqrt{\tau/m}}{V}
 =O(N^{-2})
 \qquad (m\asymp N^{-2},\ b\asymp N).
\]
Indeed \((1+|\eta|)/\sqrt{1+\eta^2}\le\sqrt2\), so no separate magnitude bound on the normalized phase is needed. On any fixed phase-near-zero range \(|\eta|\le1\), the same order holds for the average absolute derivative of \(\eta\) itself. The bound is therefore valid after averaging under the **genuine** geometric marked law, and forces all but \(O((mV\gamma)^{-1})\) of the eligible native link-generator directions to have derivative below any fixed \(\gamma>0\) on every field (up to the displayed smaller contact term). It rules out relying on uniformly transverse *typical individual links* at the original normalized scale, even where both literal row norms are large. It does not rule out chosen source-aligned directions, accumulated many-link updates, or large accepted changes. Turning this into a finite-jump sign flux would require control along the moved history under its actual marked likelihood and the genuine near-zero CDF, not just the same-field first variation. No ambient sign lower or score change is claimed.
